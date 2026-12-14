import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_479396

/-- A natural number `p` is prime if `p ≥ 2` and `p ∣ a * b` implies `p ∣ a` or `p ∣ b`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- An abelian group (equivalently, a `ℤ`-module). -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Natural number scalar multiplication on an abelian group. -/
def nsmul (A : AbGrp) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul A n x) x

/-- Integer scalar multiplication on an abelian group. -/
def zsmul (A : AbGrp) : Int → A.carrier → A.carrier
  | Int.ofNat n, x => nsmul A n x
  | Int.negSucc n, x => A.neg (nsmul A (n + 1) x)

/-- Homomorphism of abelian groups (`ℤ`-modules). -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism of an abelian group. -/
def AbHom.id (A : AbGrp) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := Eq.trans (congrArg g.toFun (f.map_add x y)) (g.map_add (f.toFun x) (f.toFun y))

/-- Zero homomorphism between abelian groups. -/
def AbHom.zero (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := Eq.symm (B.zero_add B.zero)

/-- Predicate that an abelian group homomorphism is an isomorphism. -/
def IsAbIso {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∃ g : AbHom B A, AbHom.comp g f = AbHom.id A ∧ AbHom.comp f g = AbHom.id B

/-- The zero abelian group. -/
def zeroAbGrp : AbGrp where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

/-- The abelian group `ℤ` of integers. -/
def intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The cyclic abelian group `ℤ/mℤ` for `m ≥ 1`, realized on `Fin m`. -/
def finModAbGrp (m : Nat) (hm : 1 ≤ m) : AbGrp where
  carrier := Fin m
  zero := ⟨0, hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := Fin.ext
    (Eq.trans (Nat.add_mod ((a.val + b.val) % m) c.val m)
      (Eq.trans (congrArg (fun t => (t + c.val % m) % m) (Nat.mod_mod (a.val + b.val) m))
        (Eq.trans (Eq.symm (Nat.add_mod (a.val + b.val) c.val m))
          (Eq.trans (congrArg (· % m) (Nat.add_assoc a.val b.val c.val))
            (Eq.trans (Nat.add_mod a.val (b.val + c.val) m)
              (Eq.trans (congrArg (fun t => (a.val % m + t) % m) (Eq.symm (Nat.mod_mod (b.val + c.val) m)))
                (Eq.symm (Nat.add_mod a.val ((b.val + c.val) % m) m))))))))
  zero_add a := Fin.ext (Eq.trans (congrArg (· % m) (Nat.zero_add a.val)) (Nat.mod_eq_of_lt a.isLt))
  add_zero a := Fin.ext (Eq.trans (congrArg (· % m) (Nat.add_zero a.val)) (Nat.mod_eq_of_lt a.isLt))
  add_left_neg a := Fin.ext
    (Eq.trans (Nat.add_mod ((m - a.val % m) % m) a.val m)
      (Eq.trans (congrArg (fun t => (t + a.val % m) % m) (Nat.mod_mod (m - a.val % m) m))
        (Eq.trans (Eq.symm (Nat.add_mod (m - a.val % m) a.val m))
          (Eq.trans (congrArg (fun t => (m - t + a.val) % m) (Nat.mod_eq_of_lt a.isLt))
            (Eq.trans (congrArg (· % m) (Nat.sub_add_cancel (Nat.le_of_lt a.isLt))) (Nat.mod_self m))))))
  add_comm a b := Fin.ext (congrArg (· % m) (Nat.add_comm a.val b.val))

/-- Canonical quotient homomorphism `ℤ/p^nℤ → ℤ/pℤ` for `p ≥ 1` and `n ≥ 1`. -/
def powModProj (p n : Nat) (hp : 1 ≤ p) (hpn : 1 ≤ p ^ n) (hdvd : p ∣ p ^ n) :
    AbHom (finModAbGrp (p ^ n) hpn) (finModAbGrp p hp) where
  toFun a := ⟨a.val % p, Nat.mod_lt _ hp⟩
  map_add a b := Fin.ext (Eq.trans (Nat.mod_mod_of_dvd (a.val + b.val) hdvd) (Nat.add_mod a.val b.val p))

/-- A `ℤ_{(p)}`-module: an abelian group uniquely divisible by every positive integer coprime to `p`. -/
structure ZModP (p : Nat) extends AbGrp where
  divCoprime : (s : Nat) → 1 ≤ s → Nat.gcd s p = 1 → carrier → carrier
  nsmul_divCoprime : ∀ s hs hg x, nsmul toAbGrp s (divCoprime s hs hg x) = x
  divCoprime_nsmul : ∀ s hs hg x, divCoprime s hs hg (nsmul toAbGrp s x) = x

/-- A `ℤ[p⁻¹]`-module: an abelian group uniquely divisible by `p`. -/
structure ZInvP (p : Nat) extends AbGrp where
  divP : carrier → carrier
  nsmul_divP : ∀ x, nsmul toAbGrp p (divP x) = x
  divP_nsmul : ∀ x, divP (nsmul toAbGrp p x) = x

/-- A `ℚ`-module: an abelian group uniquely divisible by every positive integer. -/
structure QMod extends AbGrp where
  divPos : (d : Nat) → 1 ≤ d → carrier → carrier
  nsmul_divPos : ∀ d hd x, nsmul toAbGrp d (divPos d hd x) = x
  divPos_nsmul : ∀ d hd x, divPos d hd (nsmul toAbGrp d x) = x

/-- Zero `ℤ_{(p)}`-module. -/
def zeroZModP (p : Nat) : ZModP p where
  toAbGrp := zeroAbGrp
  divCoprime _ _ _ _ := PUnit.unit
  nsmul_divCoprime _ _ _ _ := rfl
  divCoprime_nsmul _ _ _ _ := rfl

/-- Zero `ℤ[p⁻¹]`-module. -/
def zeroZInvP (p : Nat) : ZInvP p where
  toAbGrp := zeroAbGrp
  divP _ := PUnit.unit
  nsmul_divP _ := rfl
  divP_nsmul _ := rfl

/-- View any `ℚ`-module as a `ℤ_{(p)}`-module by restriction of scalars along `ℤ_{(p)} ↪ ℚ`. -/
def QMod.toZModP (p : Nat) (V : QMod) : ZModP p where
  toAbGrp := V.toAbGrp
  divCoprime s hs _ x := V.divPos s hs x
  nsmul_divCoprime s hs _ x := V.nsmul_divPos s hs x
  divCoprime_nsmul s hs _ x := V.divPos_nsmul s hs x

/-- Universal property of base change `A ⊗_ℤ 𝔽_p`: initial `ℤ`-module homomorphism from `A`
to a `p`-torsion abelian group. -/
def IsTensorFp (p : Nat) (A B : AbGrp) (η : AbHom A B) : Prop :=
  (∀ b : B.carrier, nsmul B p b = B.zero) ∧
  ∀ (C : AbGrp), (∀ c : C.carrier, nsmul C p c = C.zero) →
    ∀ g : AbHom A C, ∃! h : AbHom B C, AbHom.comp h η = g

/-- Universal property of localization `A[p⁻¹] = A ⊗_ℤ ℤ[p⁻¹]`. -/
def IsLocInvP (p : Nat) (A : AbGrp) (M : ZInvP p) (η : AbHom A M.toAbGrp) : Prop :=
  ∀ (M' : ZInvP p) (g : AbHom A M'.toAbGrp),
    ∃! h : AbHom M.toAbGrp M'.toAbGrp, AbHom.comp h η = g

/-- Universal property of rationalization `A_ℚ = A ⊗_ℤ ℚ`. -/
def IsLocQ (A : AbGrp) (V : QMod) (η : AbHom A V.toAbGrp) : Prop :=
  ∀ (V' : QMod) (g : AbHom A V'.toAbGrp),
    ∃! h : AbHom V.toAbGrp V'.toAbGrp, AbHom.comp h η = g

/-- A functorial localization `(-)_{(p)} : Mod(ℤ) → Mod(ℤ_{(p)})`. -/
structure LocAtPFunctor (p : Nat) where
  obj : AbGrp → ZModP p
  unit : ∀ A, AbHom A (obj A).toAbGrp
  extend : ∀ (A : AbGrp) (N' : ZModP p), AbHom A N'.toAbGrp → AbHom (obj A).toAbGrp N'.toAbGrp
  extend_unit : ∀ (A : AbGrp) (N' : ZModP p) (g : AbHom A N'.toAbGrp),
    AbHom.comp (extend A N' g) (unit A) = g
  extend_unique : ∀ (A : AbGrp) (N' : ZModP p) (g : AbHom A N'.toAbGrp)
    (h : AbHom (obj A).toAbGrp N'.toAbGrp), AbHom.comp h (unit A) = g → h = extend A N' g
  map : ∀ {A B : AbGrp}, AbHom A B → AbHom (obj A).toAbGrp (obj B).toAbGrp
  map_unit : ∀ {A B : AbGrp} (g : AbHom A B), AbHom.comp (map g) (unit A) = AbHom.comp (unit B) g

/-- A functorial localization `(-)[p⁻¹] : Mod(ℤ) → Mod(ℤ[p⁻¹])`. -/
structure LocInvPFunctor (p : Nat) where
  obj : AbGrp → ZInvP p
  unit : ∀ A, AbHom A (obj A).toAbGrp
  extend : ∀ (A : AbGrp) (M' : ZInvP p), AbHom A M'.toAbGrp → AbHom (obj A).toAbGrp M'.toAbGrp
  extend_unit : ∀ (A : AbGrp) (M' : ZInvP p) (g : AbHom A M'.toAbGrp),
    AbHom.comp (extend A M' g) (unit A) = g
  extend_unique : ∀ (A : AbGrp) (M' : ZInvP p) (g : AbHom A M'.toAbGrp)
    (h : AbHom (obj A).toAbGrp M'.toAbGrp), AbHom.comp h (unit A) = g → h = extend A M' g
  map : ∀ {A B : AbGrp}, AbHom A B → AbHom (obj A).toAbGrp (obj B).toAbGrp
  map_unit : ∀ {A B : AbGrp} (g : AbHom A B), AbHom.comp (map g) (unit A) = AbHom.comp (unit B) g

/-- The rationalization functor `F : Mod(ℤ[p⁻¹]) → Mod(ℚ)` (viewed into `Mod(ℤ_{(p)})` via
restriction of scalars), representing `M ↦ M ⊗_{ℤ[p⁻¹]} ℚ`. -/
structure RatFunctor (p : Nat) where
  obj : ZInvP p → QMod
  unit : ∀ M, AbHom M.toAbGrp (obj M).toAbGrp
  extend : ∀ (M : ZInvP p) (V' : QMod), AbHom M.toAbGrp V'.toAbGrp → AbHom (obj M).toAbGrp V'.toAbGrp
  extend_unit : ∀ (M : ZInvP p) (V' : QMod) (g : AbHom M.toAbGrp V'.toAbGrp),
    AbHom.comp (extend M V' g) (unit M) = g
  extend_unique : ∀ (M : ZInvP p) (V' : QMod) (g : AbHom M.toAbGrp V'.toAbGrp)
    (h : AbHom (obj M).toAbGrp V'.toAbGrp), AbHom.comp h (unit M) = g → h = extend M V' g
  map : ∀ {M₁ M₂ : ZInvP p}, AbHom M₁.toAbGrp M₂.toAbGrp → AbHom (obj M₁).toAbGrp (obj M₂).toAbGrp
  map_unit : ∀ {M₁ M₂ : ZInvP p} (g : AbHom M₁.toAbGrp M₂.toAbGrp),
    AbHom.comp (map g) (unit M₁) = AbHom.comp (unit M₂) g
  map_id : ∀ M, map (AbHom.id M.toAbGrp) = AbHom.id (obj M).toAbGrp
  map_comp : ∀ {M₁ M₂ M₃ : ZInvP p} (g : AbHom M₂.toAbGrp M₃.toAbGrp) (f : AbHom M₁.toAbGrp M₂.toAbGrp),
    map (AbHom.comp g f) = AbHom.comp (map g) (map f)

/-- Objects of the Artin gluing comma category `𝒞 = (Mod(ℤ_{(p)}) ↓ F)`:
triples `(N, M, f)` with `N ∈ Mod(ℤ_{(p)})`, `M ∈ Mod(ℤ[p⁻¹])`, and `f : N → F(M)`. -/
structure CommaObj (p : Nat) (F : RatFunctor p) where
  locMod : ZModP p
  invMod : ZInvP p
  glue : AbHom locMod.toAbGrp (F.obj invMod).toAbGrp

/-- Morphisms in the comma category `𝒞 = (Mod(ℤ_{(p)}) ↓ F)`. -/
structure CommaHom (p : Nat) (F : RatFunctor p) (X Y : CommaObj p F) where
  locMap : AbHom X.locMod.toAbGrp Y.locMod.toAbGrp
  invMap : AbHom X.invMod.toAbGrp Y.invMod.toAbGrp
  comm : AbHom.comp Y.glue locMap = AbHom.comp (F.map invMap) X.glue

/-- Identity morphism in `CommaObj p F`. -/
def CommaHom.id (p : Nat) (F : RatFunctor p) (X : CommaObj p F) : CommaHom p F X X where
  locMap := AbHom.id X.locMod.toAbGrp
  invMap := AbHom.id X.invMod.toAbGrp
  comm := Eq.symm (congrArg (fun h => AbHom.comp h X.glue) (F.map_id X.invMod))

/-- Composition of morphisms in `CommaObj p F`. -/
def CommaHom.comp {p : Nat} {F : RatFunctor p} {X Y Z : CommaObj p F}
    (g : CommaHom p F Y Z) (f : CommaHom p F X Y) : CommaHom p F X Z where
  locMap := AbHom.comp g.locMap f.locMap
  invMap := AbHom.comp g.invMap f.invMap
  comm := Eq.trans (congrArg (fun h => AbHom.comp h f.locMap) g.comm)
    (Eq.trans (congrArg (AbHom.comp (F.map g.invMap)) f.comm)
      (congrArg (fun h => AbHom.comp h X.glue) (Eq.symm (F.map_comp g.invMap f.invMap))))

/-- Predicate that a morphism in `𝒞` is an isomorphism. -/
def IsCommaIso {p : Nat} {F : RatFunctor p} {X Y : CommaObj p F} (f : CommaHom p F X Y) : Prop :=
  ∃ g : CommaHom p F Y X, CommaHom.comp g f = CommaHom.id p F X ∧
    CommaHom.comp f g = CommaHom.id p F Y

/-- Predicate that a morphism `k : K → X` is a kernel of `f : X → Y` in `𝒞`. -/
def IsCommaKernel {p : Nat} {F : RatFunctor p} {K X Y : CommaObj p F}
    (k : CommaHom p F K X) (f : CommaHom p F X Y) : Prop :=
  (∀ x, f.locMap.toFun (k.locMap.toFun x) = Y.locMod.zero) ∧
  (∀ m, f.invMap.toFun (k.invMap.toFun m) = Y.invMod.zero) ∧
  ∀ (T : CommaObj p F) (t : CommaHom p F T X),
    (∀ x, f.locMap.toFun (t.locMap.toFun x) = Y.locMod.zero) →
    (∀ m, f.invMap.toFun (t.invMap.toFun m) = Y.invMod.zero) →
    ∃! u : CommaHom p F T K, CommaHom.comp k u = t

/-- Predicate that a morphism `q : Y → Q` is a cokernel of `f : X → Y` in `𝒞`. -/
def IsCommaCokernel {p : Nat} {F : RatFunctor p} {X Y Q : CommaObj p F}
    (q : CommaHom p F Y Q) (f : CommaHom p F X Y) : Prop :=
  (∀ x, q.locMap.toFun (f.locMap.toFun x) = Q.locMod.zero) ∧
  (∀ m, q.invMap.toFun (f.invMap.toFun m) = Q.invMod.zero) ∧
  ∀ (T : CommaObj p F) (t : CommaHom p F Y T),
    (∀ x, t.locMap.toFun (f.locMap.toFun x) = T.locMod.zero) →
    (∀ m, t.invMap.toFun (f.invMap.toFun m) = T.invMod.zero) →
    ∃! u : CommaHom p F Q T, CommaHom.comp u q = t

/-- A short exact sequence `0 → X → Y → Z → 0` in `𝒞`. -/
def IsCommaSES {p : Nat} {F : RatFunctor p} {X Y Z : CommaObj p F}
    (i : CommaHom p F X Y) (q : CommaHom p F Y Z) : Prop :=
  IsCommaKernel i q ∧ IsCommaCokernel q i

/-- Closed immersion `i_* : Mod(ℤ_{(p)}) → 𝒞`, sending `N ↦ (N, 0, 0)`. -/
def iPush (p : Nat) (F : RatFunctor p) (N : ZModP p) : CommaObj p F where
  locMod := N
  invMod := zeroZInvP p
  glue := AbHom.zero N.toAbGrp (F.obj (zeroZInvP p)).toAbGrp

/-- Closed restriction `i^* : 𝒞 → Mod(ℤ_{(p)})`, sending `(N, M, f) ↦ N`. -/
def iStar (p : Nat) (F : RatFunctor p) (X : CommaObj p F) : ZModP p :=
  X.locMod

/-- Open extension by zero `j_! : Mod(ℤ[p⁻¹]) → 𝒞`, sending `M ↦ (0, M, 0)`. -/
def jShriek (p : Nat) (F : RatFunctor p) (M : ZInvP p) : CommaObj p F where
  locMod := zeroZModP p
  invMod := M
  glue := AbHom.zero (zeroZModP p).toAbGrp (F.obj M).toAbGrp

/-- Open restriction `j^* : 𝒞 → Mod(ℤ[p⁻¹])`, sending `(N, M, f) ↦ M`. -/
def jPull (p : Nat) (F : RatFunctor p) (X : CommaObj p F) : ZInvP p :=
  X.invMod

/-- Open pushforward `j_* : Mod(ℤ[p⁻¹]) → 𝒞`, sending `M ↦ (F(M), M, id)`. -/
def jPush (p : Nat) (F : RatFunctor p) (M : ZInvP p) : CommaObj p F where
  locMod := (F.obj M).toZModP p
  invMod := M
  glue := AbHom.id (F.obj M).toAbGrp

/-- Predicate that a `ℤ`-module `A` with projections `(π₁, π₂)` is the fiber product
`N ×_{F(M)} M` of `X = (N, M, f)`. -/
def IsFiberProd (p : Nat) (F : RatFunctor p) (X : CommaObj p F)
    (A : AbGrp) (π₁ : AbHom A X.locMod.toAbGrp) (π₂ : AbHom A X.invMod.toAbGrp) : Prop :=
  AbHom.comp X.glue π₁ = AbHom.comp (F.unit X.invMod) π₂ ∧
  ∀ (T : AbGrp) (g₁ : AbHom T X.locMod.toAbGrp) (g₂ : AbHom T X.invMod.toAbGrp),
    AbHom.comp X.glue g₁ = AbHom.comp (F.unit X.invMod) g₂ →
    ∃! u : AbHom T A, AbHom.comp π₁ u = g₁ ∧ AbHom.comp π₂ u = g₂

/-- The universality condition from the problem: `f : N → F(M)` is universal among
`ℤ_{(p)}`-module homomorphisms from `N` to a `ℚ`-module. -/
def IsUniversalObj (p : Nat) (F : RatFunctor p) (X : CommaObj p F) : Prop :=
  IsLocQ X.locMod.toAbGrp (F.obj X.invMod) X.glue

/-- Natural endomorphisms of the identity functor on `𝒞 = (Mod(ℤ_{(p)}) ↓ F)` (the center `Z(𝒞)`). -/
structure NatEndId (p : Nat) (F : RatFunctor p) where
  app : (X : CommaObj p F) → CommaHom p F X X
  natural : ∀ {X Y : CommaObj p F} (h : CommaHom p F X Y),
    CommaHom.comp (app Y) h = CommaHom.comp h (app X)

/-- Main theorem answering MathOverflow 479396 on Artin gluing for quasicoherent sheaves /
modules over `Spec ℤ`:
1. Naive gluing `Mod(ℤ) → Mod(𝔽_p) × Mod(ℤ[p⁻¹])` is not conservative: for every prime `p`
   and `n ≥ 2`, `ℤ/p^nℤ → ℤ/pℤ` becomes an isomorphism after base change to both `𝔽_p` and
   `ℤ[p⁻¹]`, yet is not an isomorphism.
2. All three localization functors `(-)_{(p)}`, `(-)[p⁻¹]`, and `F = (- ⊗_{ℤ[p⁻¹]} ℚ)` exist;
   the Artin gluing comma category `𝒞 = (Mod(ℤ_{(p)}) ↓ F)` has all kernels and cokernels and
   carries a full six-functor recollement `(i^*, i_*, i^!, j_!, j^*, j_*)` with canonical short
   exact sequence `0 → j_!(M) → (N, M, f) → i_*(N) → 0` for every object.
3. For any `(N, M, f) ∈ 𝒞`, the universality condition (`IsUniversalObj`) holds if and only if
   the induced `ℚ`-linear comparison map `N_ℚ → F(M)` is an isomorphism.
4. Flat descent / bipullback equivalence: the canonical functor `Φ : Mod(ℤ) → 𝒞` lands in the
   full subcategory `𝒞_univ` of universal objects, is fully faithful, realizes every `A ∈ Mod(ℤ)`
   as the fiber product of `Φ(A)`, and for every universal `X ∈ 𝒞_univ` the canonical map
   `Φ(N ×_{F(M)} M) → X` is an isomorphism in `𝒞`.
5. `𝒞` is strictly larger than `Mod(ℤ)` (with non-universal objects `j_!(ℤ[p⁻¹])` and `i_*(ℤ_{(p)})`
   having zero Homs in both directions yet a non-split short exact sequence
   `0 → j_!(ℤ[p⁻¹]) → Φ(ℤ) → i_*(ℤ_{(p)}) → 0`), while its center satisfies `Z(𝒞) ≃ ℤ`. -/
theorem main :
    -- (1) Non-conservativity of Mod(ℤ) → Mod(𝔽_p) × Mod(ℤ[p⁻¹])
    (∀ (p n : Nat) (hp : IsPrime p) (hn : 2 ≤ n)
        (hp1 : 1 ≤ p) (hpn : 1 ≤ p ^ n) (hdvd : p ∣ p ^ n),
      let π := powModProj p n hp1 hpn hdvd
      ¬ IsAbIso π ∧
      (∀ (B₁ B₂ : AbGrp) (η₁ : AbHom (finModAbGrp (p ^ n) hpn) B₁)
          (η₂ : AbHom (finModAbGrp p hp1) B₂),
        IsTensorFp p (finModAbGrp (p ^ n) hpn) B₁ η₁ →
        IsTensorFp p (finModAbGrp p hp1) B₂ η₂ →
        ∃ f : AbHom B₁ B₂, AbHom.comp f η₁ = AbHom.comp η₂ π ∧ IsAbIso f) ∧
      (∀ (M₁ M₂ : ZInvP p) (ι₁ : AbHom (finModAbGrp (p ^ n) hpn) M₁.toAbGrp)
          (ι₂ : AbHom (finModAbGrp p hp1) M₂.toAbGrp),
        IsLocInvP p (finModAbGrp (p ^ n) hpn) M₁ ι₁ →
        IsLocInvP p (finModAbGrp p hp1) M₂ ι₂ →
        ∃ g : AbHom M₁.toAbGrp M₂.toAbGrp, AbHom.comp g ι₁ = AbHom.comp ι₂ π ∧ IsAbIso g)) ∧
    -- (2)-(5) For every prime p: existence of localization functors, abelian recollement on 𝒞,
    -- universality iff localization isomorphism, flat descent Mod(ℤ) ≃ 𝒞_univ, and structure of 𝒞
    (∀ (p : Nat), IsPrime p →
      Nonempty (LocAtPFunctor p) ∧ Nonempty (LocInvPFunctor p) ∧ Nonempty (RatFunctor p) ∧
      (∀ (F : RatFunctor p),
        -- (2a) Kernels and cokernels exist in 𝒞
        (∀ (X Y : CommaObj p F) (f : CommaHom p F X Y),
          (∃ (K : CommaObj p F) (k : CommaHom p F K X), IsCommaKernel k f) ∧
          (∃ (Q : CommaObj p F) (q : CommaHom p F Y Q), IsCommaCokernel q f)) ∧
        -- (2b) Six-functor recollement (i^*, i_*, i^!, j_!, j^*, j_*) and canonical SES
        ((∀ (X : CommaObj p F) (N : ZModP p),
            Nonempty (CommaHom p F X (iPush p F N) ≃ AbHom (iStar p F X).toAbGrp N.toAbGrp)) ∧
         (∃ iShriek : CommaObj p F → ZModP p,
            (∀ (N : ZModP p) (X : CommaObj p F),
              Nonempty (CommaHom p F (iPush p F N) X ≃ AbHom N.toAbGrp (iShriek X).toAbGrp)) ∧
            (∀ (M : ZInvP p) (x : (iShriek (jPush p F M)).carrier),
              x = (iShriek (jPush p F M)).zero)) ∧
         (∀ (M : ZInvP p) (X : CommaObj p F),
            Nonempty (CommaHom p F (jShriek p F M) X ≃ AbHom M.toAbGrp (jPull p F X).toAbGrp)) ∧
         (∀ (X : CommaObj p F) (M : ZInvP p),
            Nonempty (CommaHom p F X (jPush p F M) ≃ AbHom (jPull p F X).toAbGrp M.toAbGrp)) ∧
         (∀ (N₁ N₂ : ZModP p),
            Nonempty (AbHom N₁.toAbGrp N₂.toAbGrp ≃ CommaHom p F (iPush p F N₁) (iPush p F N₂))) ∧
         (∀ (M₁ M₂ : ZInvP p),
            Nonempty (AbHom M₁.toAbGrp M₂.toAbGrp ≃ CommaHom p F (jShriek p F M₁) (jShriek p F M₂)) ∧
            Nonempty (AbHom M₁.toAbGrp M₂.toAbGrp ≃ CommaHom p F (jPush p F M₁) (jPush p F M₂))) ∧
         (∀ (X : CommaObj p F),
            ∃ (i : CommaHom p F (jShriek p F (jPull p F X)) X)
              (q : CommaHom p F X (iPush p F (iStar p F X))),
              IsCommaSES i q)) ∧
        -- (3) Universality iff induced comparison map N_ℚ → F(M) is an isomorphism
        (∀ (X : CommaObj p F) (V : QMod) (η : AbHom X.locMod.toAbGrp V.toAbGrp),
          IsLocQ X.locMod.toAbGrp V η →
          (IsUniversalObj p F X ↔
            ∃ h : AbHom V.toAbGrp (F.obj X.invMod).toAbGrp,
              AbHom.comp h η = X.glue ∧ IsAbIso h)) ∧
        -- (4) Flat descent / bipullback equivalence Mod(ℤ) ≃ 𝒞_univ
        (∀ (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p),
          ∃ Φ : AbGrp → CommaObj p F,
            (∀ A, (Φ A).locMod = Lp.obj A ∧ (Φ A).invMod = Li.obj A ∧
              ∃ eLoc : (Φ A).locMod = Lp.obj A, ∃ eInv : (Φ A).invMod = Li.obj A,
                ∀ a : A.carrier,
                  (Φ A).glue.toFun (eLoc ▸ (Lp.unit A).toFun a) =
                  (F.unit (Φ A).invMod).toFun (eInv ▸ (Li.unit A).toFun a)) ∧
            (∀ A, IsUniversalObj p F (Φ A)) ∧
            (∀ A B, Nonempty (AbHom A B ≃ CommaHom p F (Φ A) (Φ B))) ∧
            (∀ A, ∃ (π₁ : AbHom A (Φ A).locMod.toAbGrp) (π₂ : AbHom A (Φ A).invMod.toAbGrp),
              IsFiberProd p F (Φ A) A π₁ π₂) ∧
            (∀ (X : CommaObj p F), IsUniversalObj p F X →
              ∃ (A : AbGrp) (π₁ : AbHom A X.locMod.toAbGrp) (π₂ : AbHom A X.invMod.toAbGrp),
                IsFiberProd p F X A π₁ π₂ ∧
                ∃ ε : CommaHom p F (Φ A) X, IsCommaIso ε)) ∧
        -- (5) Strictness of Mod(ℤ) ⊊ 𝒞, non-split recollement SES, and center Z(𝒞) ≃ ℤ
        (∀ (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p),
          let N₀ := Lp.obj intAbGrp
          let M₀ := Li.obj intAbGrp
          ¬ IsUniversalObj p F (jShriek p F M₀) ∧
          ¬ IsUniversalObj p F (iPush p F N₀) ∧
          (∀ h : CommaHom p F (jShriek p F M₀) (iPush p F N₀),
            (∀ x, h.locMap.toFun x = N₀.zero) ∧ (∀ m, h.invMap.toFun m = PUnit.unit)) ∧
          (∀ h : CommaHom p F (iPush p F N₀) (jShriek p F M₀),
            (∀ x, h.locMap.toFun x = PUnit.unit) ∧ (∀ m, h.invMap.toFun m = M₀.zero)) ∧
          (∃ (X : CommaObj p F) (i : CommaHom p F (jShriek p F M₀) X)
              (q : CommaHom p F X (iPush p F N₀)),
            IsUniversalObj p F X ∧ IsCommaSES i q ∧
            ¬ ∃ s : CommaHom p F (iPush p F N₀) X,
                CommaHom.comp q s = CommaHom.id p F (iPush p F N₀))) ∧
        (Nonempty (NatEndId p F ≃ Int) ∧
          ∀ (η : NatEndId p F), ∃! k : Int,
            ∀ (X : CommaObj p F),
              (∀ x, (η.app X).locMap.toFun x = zsmul X.locMod.toAbGrp k x) ∧
              (∀ m, (η.app X).invMap.toFun m = zsmul X.invMod.toAbGrp k m)))) := by
  sorry

end OMA.S_mo_479396
