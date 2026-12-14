import Mathlib.Logic.Basic

namespace OMA.S_mo_334985

/-- A commutative, not necessarily unital ring. -/
structure CommNonUnitalRing where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- A unital commutative ring. -/
structure CommUnitalRing extends CommNonUnitalRing where
  one : Carrier
  one_mul : ∀ x, mul one x = x

/-- A homomorphism of not-necessarily-unital rings. -/
structure NonUnitalRingHom (A B : CommNonUnitalRing) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- A unital homomorphism of unital commutative rings. -/
structure UnitalRingHom (A B : CommUnitalRing) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- An extension of a unital commutative ring `C` by a commutative (possibly non-unital)
ring `K`: a unital commutative ring `R` with `φ : K → R` and unital `ψ : R → C`
satisfying `Im φ = Ker ψ`, `φ` injective, and `ψ` surjective. -/
structure RingExtension (K : CommNonUnitalRing) (C : CommUnitalRing) where
  R : CommUnitalRing
  φ : NonUnitalRingHom K R.toCommNonUnitalRing
  ψ : UnitalRingHom R C
  φ_inj : ∀ x y, φ.toFun x = φ.toFun y → x = y
  comp_zero : ∀ k, ψ.toFun (φ.toFun k) = C.zero
  ker_sub_im : ∀ r, ψ.toFun r = C.zero → ∃ k, φ.toFun k = r
  ψ_surj : ∀ c, ∃ r, ψ.toFun r = c

/-- Equivalence (isomorphism) of two extensions `E1` and `E2` of `C` by `K`
making the rhomb-like diagram commute. -/
structure ExtIso {K : CommNonUnitalRing} {C : CommUnitalRing}
    (E1 E2 : RingExtension K C) where
  fwd : UnitalRingHom E1.R E2.R
  bwd : UnitalRingHom E2.R E1.R
  left_inv : ∀ r, bwd.toFun (fwd.toFun r) = r
  right_inv : ∀ r, fwd.toFun (bwd.toFun r) = r
  comm_φ : ∀ k, fwd.toFun (E1.φ.toFun k) = E2.φ.toFun k
  comm_ψ : ∀ r, E2.ψ.toFun (fwd.toFun r) = E1.ψ.toFun r

/-- A `C`-module structure on `K` (compatible with a square-zero ring `K`). -/
structure CModule (K : CommNonUnitalRing) (C : CommUnitalRing) where
  smul : C.Carrier → K.Carrier → K.Carrier
  smul_add : ∀ c x y, smul c (K.add x y) = K.add (smul c x) (smul c y)
  add_smul : ∀ c1 c2 x, smul (C.add c1 c2) x = K.add (smul c1 x) (smul c2 x)
  mul_smul : ∀ c1 c2 x, smul (C.mul c1 c2) x = smul c1 (smul c2 x)
  one_smul : ∀ x, smul C.one x = x

/-- An extension `E` induces a `C`-module structure `M` on `K` when `E.φ (M.smul c k) = r * E.φ k`
for every `r` lifting `c`. -/
def InducesCModule {K : CommNonUnitalRing} {C : CommUnitalRing}
    (M : CModule K C) (E : RingExtension K C) : Prop :=
  ∀ r k, E.φ.toFun (M.smul (E.ψ.toFun r) k) = E.R.mul r (E.φ.toFun k)

/-- A Harrison / Mac Lane 2-cocycle `(α, β)` of a commutative unital ring `C`
with coefficients in a `C`-module `(K, M)`. -/
structure HarrisonCocycle (K : CommNonUnitalRing) (C : CommUnitalRing)
    (M : CModule K C) where
  α : C.Carrier → C.Carrier → K.Carrier
  β : C.Carrier → C.Carrier → K.Carrier
  α_comm : ∀ x y, α x y = α y x
  α_zero : ∀ x, α C.zero x = K.zero
  α_assoc : ∀ x y z,
    K.add (α x y) (α (C.add x y) z) = K.add (α y z) (α x (C.add y z))
  β_comm : ∀ x y, β x y = β y x
  β_one : ∀ x, β C.one x = K.zero
  β_zero : ∀ x, β C.zero x = K.zero
  β_assoc : ∀ x y z,
    K.add (M.smul x (β y z)) (β x (C.mul y z)) =
      K.add (M.smul z (β x y)) (β (C.mul x y) z)
  distrib_compat : ∀ x y z,
    K.add (M.smul x (α y z)) (β x (C.add y z)) =
      K.add (α (C.mul x y) (C.mul x z)) (K.add (β x y) (β x z))

/-- A 2-cocycle `(α, β)` is a Harrison 2-coboundary if it arises from a normalized
cochain `h : C → K` with `h 0 = 0` and `h 1 = 0`. -/
def IsHarrisonCoboundary {K : CommNonUnitalRing} {C : CommUnitalRing}
    (M : CModule K C) (c : HarrisonCocycle K C M) : Prop :=
  ∃ h : C.Carrier → K.Carrier,
    h C.zero = K.zero ∧
    h C.one = K.zero ∧
    (∀ x y, c.α x y = K.add (h (C.add x y)) (K.neg (K.add (h x) (h y)))) ∧
    (∀ x y, c.β x y = K.add (h (C.mul x y)) (K.neg (K.add (M.smul x (h y)) (M.smul y (h x)))))

/-- Cohomologous Harrison 2-cocycles (differing by a Harrison 2-coboundary). -/
def Cohomologous {K : CommNonUnitalRing} {C : CommUnitalRing}
    (M : CModule K C) (c1 c2 : HarrisonCocycle K C M) : Prop :=
  ∃ h : C.Carrier → K.Carrier,
    h C.zero = K.zero ∧
    h C.one = K.zero ∧
    (∀ x y, K.add (c1.α x y) (K.neg (c2.α x y)) =
      K.add (h (C.add x y)) (K.neg (K.add (h x) (h y)))) ∧
    (∀ x y, K.add (c1.β x y) (K.neg (c2.β x y)) =
      K.add (h (C.mul x y)) (K.neg (K.add (M.smul x (h y)) (M.smul y (h x)))))

/-- A normalized set-theoretic section `s : C → E.R` of an extension `E`. -/
structure ExtensionSection {K : CommNonUnitalRing} {C : CommUnitalRing}
    (E : RingExtension K C) where
  sec : C.Carrier → E.R.Carrier
  sec_zero : sec C.zero = E.R.zero
  sec_one : sec C.one = E.R.one
  sec_spec : ∀ x, E.ψ.toFun (sec x) = x

/-- An extension `E` realizes a Harrison 2-cocycle `c` when `E` induces `M` and admits
a normalized section `s` whose additive and multiplicative factor sets equal `c`. -/
def IsCocycleExtension {K : CommNonUnitalRing} {C : CommUnitalRing}
    (M : CModule K C) (c : HarrisonCocycle K C M) (E : RingExtension K C) : Prop :=
  InducesCModule M E ∧
  ∃ s : ExtensionSection E,
    (∀ x y, E.R.add (s.sec (C.add x y)) (E.R.neg (E.R.add (s.sec x) (s.sec y))) =
      E.φ.toFun (c.α x y)) ∧
    (∀ x y, E.R.add (s.sec (C.mul x y)) (E.R.neg (E.R.mul (s.sec x) (s.sec y))) =
      E.φ.toFun (c.β x y))

/-- An extension `E` is split if `E.ψ` admits a unital ring-homomorphism section. -/
def IsSplitExtension {K : CommNonUnitalRing} {C : CommUnitalRing}
    (E : RingExtension K C) : Prop :=
  ∃ s : UnitalRingHom C E.R, ∀ x, E.ψ.toFun (s.toFun x) = x

/-- A multiplier (homothetism / bitranslation) on a commutative ring `K`:
an additive map `m : K → K` satisfying `m (x * y) = (m x) * y`. -/
structure Multiplier (K : CommNonUnitalRing) where
  toFun : K.Carrier → K.Carrier
  map_add : ∀ x y, toFun (K.add x y) = K.add (toFun x) (toFun y)
  map_mul_left : ∀ x y, toFun (K.mul x y) = K.mul (toFun x) y

/-- Faithfulness (trivial annihilator) of `K`: `Ann(K) = 0`. -/
def IsFaithful (K : CommNonUnitalRing) : Prop :=
  ∀ a, (∀ x, K.mul a x = K.zero) → a = K.zero

/-- Inner multiplier induced by `k ∈ K`: `x ↦ k * x`. -/
def innerMultiplier (K : CommNonUnitalRing) (k : K.Carrier) : Multiplier K where
  toFun := fun x => K.mul k x
  map_add := fun x y => K.left_distrib k x y
  map_mul_left := fun x y => (K.mul_assoc k x y).symm

/-- Identity multiplier `x ↦ x`. -/
def idMultiplier (K : CommNonUnitalRing) : Multiplier K where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_mul_left := fun _ _ => rfl

/-- Composition of two multipliers. -/
def compMultiplier {K : CommNonUnitalRing} (m1 m2 : Multiplier K) : Multiplier K where
  toFun := fun x => m1.toFun (m2.toFun x)
  map_add := fun x y => by rw [m2.map_add, m1.map_add]
  map_mul_left := fun x y => by rw [m2.map_mul_left, m1.map_mul_left]

/-- Pointwise addition of two multipliers. -/
def addMultiplier {K : CommNonUnitalRing} (m1 m2 : Multiplier K) : Multiplier K where
  toFun := fun x => K.add (m1.toFun x) (m2.toFun x)
  map_add := fun x y => by
    rw [m1.map_add, m2.map_add, K.add_assoc, K.add_assoc]
    congr 1
    rw [← K.add_assoc, K.add_comm (m1.toFun y), K.add_assoc]
  map_mul_left := fun x y => by
    rw [m1.map_mul_left, m2.map_mul_left, K.mul_comm (K.add (m1.toFun x) (m2.toFun x)) y,
        K.left_distrib, K.mul_comm y, K.mul_comm y]

/-- Agreement of two multipliers modulo inner multipliers `ι_K(K)`. -/
def SameOuterMultiplier {K : CommNonUnitalRing} (m1 m2 : Multiplier K) : Prop :=
  ∃ k, ∀ x, K.add (m1.toFun x) (K.neg (m2.toFun x)) = K.mul k x

/-- A lifted outer-multiplier homomorphism `C → Ω(K)/ι_K(K)` (Everett / Mac Lane datum). -/
structure OuterMultiplierHom (K : CommNonUnitalRing) (C : CommUnitalRing) where
  lift : C.Carrier → Multiplier K
  map_zero : SameOuterMultiplier (lift C.zero) (innerMultiplier K K.zero)
  map_one : SameOuterMultiplier (lift C.one) (idMultiplier K)
  map_add : ∀ x y, SameOuterMultiplier (lift (C.add x y)) (addMultiplier (lift x) (lift y))
  map_mul : ∀ x y, SameOuterMultiplier (lift (C.mul x y)) (compMultiplier (lift x) (lift y))

-- Concrete algebraic witnesses: F_2, F_2 (square-zero), Z/4Z, F_3, Z, and 2Z

def f2Unital : CommUnitalRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := fun x => x
  mul := and
  add_assoc := Bool.xor_assoc
  add_comm := Bool.xor_comm
  zero_add := Bool.false_xor
  add_neg_cancel := Bool.xor_self
  mul_assoc := Bool.and_assoc
  mul_comm := Bool.and_comm
  one_mul := Bool.true_and
  left_distrib := Bool.and_xor_distrib_left

def f2ZeroMult : CommNonUnitalRing where
  Carrier := Bool
  zero := false
  add := xor
  neg := fun x => x
  mul := fun _ _ => false
  add_assoc := Bool.xor_assoc
  add_comm := Bool.xor_comm
  zero_add := Bool.false_xor
  add_neg_cancel := Bool.xor_self
  mul_assoc := fun _ _ _ => rfl
  mul_comm := fun _ _ => rfl
  left_distrib := fun _ _ _ => rfl

def f2ZeroCMod : CModule f2ZeroMult f2Unital where
  smul := and
  smul_add := fun c x y => Bool.and_xor_distrib_left c x y
  add_smul := fun c1 c2 x => Bool.and_xor_distrib_right c1 c2 x
  mul_smul := fun c1 c2 x => Bool.and_assoc c1 c2 x
  one_smul := Bool.true_and

def z4Unital : CommUnitalRing where
  Carrier := Fin 4
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

def f3Unital : CommUnitalRing where
  Carrier := Fin 3
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

def intUnital : CommUnitalRing where
  Carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

def twoZRing : CommNonUnitalRing where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (-·)
  mul := fun a b => 2 * a * b
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := fun a b c => by
    show 2 * (2 * a * b) * c = 2 * a * (2 * b * c)
    calc 2 * (2 * a * b) * c
        = 2 * ((2 * a * b) * c) := Int.mul_assoc 2 (2 * a * b) c
      _ = 2 * (2 * a * (b * c)) := by rw [Int.mul_assoc (2 * a) b c]
      _ = 2 * (a * (2 * (b * c))) := by
          rw [Int.mul_assoc 2 a (b * c), Int.mul_comm 2 (a * (b * c)),
              Int.mul_assoc a (b * c) 2, Int.mul_comm (b * c) 2]
      _ = (2 * a) * (2 * b * c) := by
          rw [← Int.mul_assoc 2 a (2 * (b * c)), ← Int.mul_assoc 2 b c]
  mul_comm := fun a b => by
    show 2 * a * b = 2 * b * a
    rw [Int.mul_assoc, Int.mul_comm a b, ← Int.mul_assoc]
  left_distrib := fun a b c => by
    show 2 * a * (b + c) = 2 * a * b + 2 * a * c
    exact Int.mul_add (2 * a) b c

theorem main :
    -- Part 1 (Square-Zero Classification via Harrison Cohomology H^2_Har(C, M)):
    -- (1a) Every extension E of C by a square-zero ring K with a section induces a canonical
    --      C-module structure M on K and a Harrison 2-cocycle realizing E;
    --      any two sections of E induce cohomologous cocycles.
    (∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (hsq : ∀ x y : K.Carrier, K.mul x y = K.zero)
       (E : RingExtension K C),
       ∃ M : CModule K C, InducesCModule M E ∧
         (∀ s : ExtensionSection E, ∃ c : HarrisonCocycle K C M,
            IsCocycleExtension M c E ∧
            ∀ s' : ExtensionSection E, ∃ c' : HarrisonCocycle K C M,
              IsCocycleExtension M c' E ∧ Cohomologous M c c')) ∧
    -- (1b) Conversely, every Harrison 2-cocycle c ∈ Z^2_Har(C, M) is realized by an extension E_c,
    --      two cocycle extensions are isomorphic iff their cocycles are cohomologous,
    --      and a cocycle extension splits iff its cocycle is a Harrison 2-coboundary.
    (∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (hsq : ∀ x y : K.Carrier, K.mul x y = K.zero)
       (M : CModule K C) (c : HarrisonCocycle K C M),
       ∃ E : RingExtension K C, IsCocycleExtension M c E) ∧
    (∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (M : CModule K C) (c1 c2 : HarrisonCocycle K C M)
       (E1 E2 : RingExtension K C),
       IsCocycleExtension M c1 E1 → IsCocycleExtension M c2 E2 →
       (Nonempty (ExtIso E1 E2) ↔ Cohomologous M c1 c2)) ∧
    (∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (M : CModule K C) (c : HarrisonCocycle K C M) (E : RingExtension K C),
       IsCocycleExtension M c E →
       (IsSplitExtension E ↔ IsHarrisonCoboundary M c)) ∧
    -- Part 2 (General / Faithful Classification via Multiplier Ring Ω(K)):
    -- When K is faithful (Ann(K) = 0), isomorphism classes of extensions of C by K
    -- are parametrized bijectively by outer-multiplier homomorphisms θ : C → Ω(K)/ι_K(K).
    (∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (hfaith : IsFaithful K) (θ : OuterMultiplierHom K C),
       ∃ E : RingExtension K C,
         (∀ r, ∃ m : Multiplier K,
            SameOuterMultiplier m (θ.lift (E.ψ.toFun r)) ∧
            ∀ k, E.φ.toFun (m.toFun k) = E.R.mul r (E.φ.toFun k)) ∧
         (∀ E' : RingExtension K C,
            (∀ r, ∃ m : Multiplier K,
               SameOuterMultiplier m (θ.lift (E'.ψ.toFun r)) ∧
               ∀ k, E'.φ.toFun (m.toFun k) = E'.R.mul r (E'.φ.toFun k)) →
            Nonempty (ExtIso E E'))) ∧
    -- Part 3 (Concrete Positive & Negative Witnesses):
    -- (3a) Non-split square-zero witness: Z/4Z and split F_2[ε]/(ε^2) are non-isomorphic
    --      extensions of F_2 by F_2 (square-zero), witnessed by a non-coboundary Harrison 2-cocycle.
    (∃ (Esplit EZ4 : RingExtension f2ZeroMult f2Unital)
       (cZ4 : HarrisonCocycle f2ZeroMult f2Unital f2ZeroCMod),
       EZ4.R = z4Unital ∧
       IsSplitExtension Esplit ∧
       IsCocycleExtension f2ZeroCMod cZ4 EZ4 ∧
       ¬ IsHarrisonCoboundary f2ZeroCMod cZ4 ∧
       ¬ IsSplitExtension EZ4 ∧
       ¬ Nonempty (ExtIso Esplit EZ4)) ∧
    -- (3b) Faithful pullback witness: 2Z is faithful and 0 → 2Z → Z → F_2 → 0 is parametrized
    --      uniquely by its outer-multiplier homomorphism F_2 → Ω(2Z)/2Z.
    (IsFaithful twoZRing ∧
     ∃ (E2Z : RingExtension twoZRing f2Unital)
       (θ : OuterMultiplierHom twoZRing f2Unital),
       E2Z.R = intUnital ∧
       (∀ r, ∃ m : Multiplier twoZRing,
          SameOuterMultiplier m (θ.lift (E2Z.ψ.toFun r)) ∧
          ∀ k, E2Z.φ.toFun (m.toFun k) = E2Z.R.mul r (E2Z.φ.toFun k))) ∧
    -- (3c) Obstruction witness: no extension 0 → 2Z → R → F_3 → 0 exists.
    (¬ Nonempty (RingExtension twoZRing f3Unital)) := by
  sorry

end OMA.S_mo_334985
