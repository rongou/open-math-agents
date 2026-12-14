import Mathlib.Logic.Basic

/-!
# MathOverflow 135799: Finite tor dimension in Quillen's paper

This file formalizes the exact relationship between Quillen's notion of a morphism of
**finite tor dimension** and the Stacks Project / SGA 6 notion of a **perfect morphism**:

1. **Noetherian Finite-Type Pseudo-Coherence (Stacks Project Tag 0682 / Tag 064T)**:
   - Over any Noetherian commutative ring `P`, every finitely generated `P`-module `M`
     is `m`-pseudo-coherent for all `m : Nat` (admits a finite free resolution of every length).
   - Hence any ring homomorphism `φ : A → B` admitting a finite-type Noetherian presentation
     `A → P ↠ B` is pseudo-coherent.

2. **Positive Equivalence (Quillen's Setting — Proper / Quasi-Projective / Locally of Finite Type
   over a Noetherian Base)**:
   - A ring map `φ : A → B` is *perfect* (Stacks Project Tag 0685) iff it is both
     *pseudo-coherent* and *of finite tor dimension*.
   - For any morphism `φ : A → B` admitting a finite-type Noetherian presentation (in particular,
     any locally-of-finite-type, quasi-projective, or proper morphism to a Noetherian scheme,
     without needing ample line bundles), **Quillen's finite tor dimension is equivalent to
     Stacks Project perfectness**: `HasFiniteTorDim φ ↔ IsPerfectMap φ`.

3. **Negative Answer Without Finite Type (Necessity of Pseudo-Coherence on Noetherian Schemes)**:
   - Even when both source and target are Noetherian affine schemes (with ample line bundles),
     finite tor dimension does **not** imply perfectness without finite type / pseudo-coherence.
   - Concrete witness: the canonical localization `ℤ → ℚ` (`Spec(ℚ) → Spec(ℤ)`). Both `ℤ` and `ℚ`
     are Noetherian rings; `ℚ` is flat over `ℤ` via the equational criterion (Stacks Project
     Tag 00HK), so `ℤ → ℚ` has finite tor dimension `0`; yet `ℚ` is not a finitely generated
     `ℤ`-algebra, so `ℤ → ℚ` is neither pseudo-coherent nor perfect.
-/

namespace OMA.S_mo_135799

/-! ## Section 1: Commutative Rings, Homomorphisms, Modules, and Submodules -/

/-- A commutative unital ring. -/
structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Commutative ring homomorphism. -/
structure RingHomData (R S : CommRingData) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- A module over a commutative ring `R`. -/
structure ModData (R : CommRingData) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-module homomorphism. -/
structure ModHomData {R : CommRingData} (M N : ModData R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Submodule of an `R`-module `M`. -/
structure SubmodData {R : CommRingData} (M : ModData R) where
  mem : M.carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  smul_mem : ∀ r {x}, mem x → mem (M.smul r x)

/-- Restriction of scalars along `φ : R → S`, viewing `S` as an `R`-module. -/
def restrictMod {R S : CommRingData} (φ : RingHomData R S) : ModData R where
  carrier := S.carrier
  zero := S.zero
  add := S.add
  neg := S.neg
  smul := fun r s => S.mul (φ.toFun r) s
  add_assoc := S.add_assoc
  add_comm := S.add_comm
  zero_add := S.zero_add
  add_left_neg := S.add_left_neg
  one_smul := fun x => by rw [φ.map_one, S.one_mul]
  mul_smul := fun r s x => by rw [φ.map_mul, S.mul_assoc]
  smul_add := fun r x y => S.left_distrib (φ.toFun r) x y
  add_smul := fun r s x => by
    rw [φ.map_add, S.mul_comm, S.left_distrib, S.mul_comm x, S.mul_comm x]

/-- Finite free `R`-module `R^n = Fin n → R`. -/
def freeMod (R : CommRingData) (n : Nat) : ModData R where
  carrier := Fin n → R.carrier
  zero := fun _ => R.zero
  add := fun u v i => R.add (u i) (v i)
  neg := fun u i => R.neg (u i)
  smul := fun r u i => R.mul r (u i)
  add_assoc := fun u v w => funext fun i => R.add_assoc (u i) (v i) (w i)
  add_comm := fun u v => funext fun i => R.add_comm (u i) (v i)
  zero_add := fun u => funext fun i => R.zero_add (u i)
  add_left_neg := fun u => funext fun i => R.add_left_neg (u i)
  one_smul := fun u => funext fun i => R.one_mul (u i)
  mul_smul := fun r s u => funext fun i => R.mul_assoc r s (u i)
  smul_add := fun r u v => funext fun i => R.left_distrib r (u i) (v i)
  add_smul := fun r s u => funext fun i => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm (u i), R.mul_comm (u i)]

/-! ## Section 2: Exactness, Noetherian Rings, Pseudo-Coherence, Flatness, and Perfectness -/

/-- Exactness of `A ─f→ B ─g→ C` at `B`: `im(f) = ker(g)`. -/
def IsExactAt {R : CommRingData} {A B C : ModData R}
    (f : ModHomData A B) (g : ModHomData B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- A module `M` is finitely generated if it is a quotient of `R^n` for some `n`. -/
def IsFinitelyGeneratedMod {R : CommRingData} (M : ModData R) : Prop :=
  ∃ (n : Nat) (π : ModHomData (freeMod R n) M), ∀ m, ∃ v, π.toFun v = m

/-- A commutative ring `R` is Noetherian if every submodule of every finite free module `R^n`
    is finitely generated (i.e., the image of a linear map `R^m → R^n`). -/
def IsNoetherianRing (R : CommRingData) : Prop :=
  ∀ (n : Nat) (P : SubmodData (freeMod R n)),
    ∃ (m : Nat) (π : ModHomData (freeMod R m) (freeMod R n)),
      ∀ v, P.mem v ↔ ∃ u, π.toFun u = v

/-- Finite free resolution of `M` of length `m` (SGA 6 / Stacks Project Tag 064T):
    `F_m → F_{m-1} → … → F_0 → M → 0` exact. -/
inductive HasFreeResOfLength {R : CommRingData} : Nat → ModData R → Prop
  | zero {M : ModData R} (n : Nat) (ε : ModHomData (freeMod R n) M)
      (hsurj : ∀ x, ∃ v, ε.toFun v = x) :
      HasFreeResOfLength 0 M
  | succ {m : Nat} {M : ModData R} (n : Nat) (ε : ModHomData (freeMod R n) M)
      (hsurj : ∀ x, ∃ v, ε.toFun v = x)
      (n' : Nat) (d : ModHomData (freeMod R n') (freeMod R n))
      (hex : IsExactAt d ε)
      (K : ModData R) (ι : ModHomData K (freeMod R n))
      (hK : ∀ v, ε.toFun v = M.zero ↔ ∃ k, ι.toFun k = v)
      (hK_inj : ∀ k₁ k₂, ι.toFun k₁ = ι.toFun k₂ → k₁ = k₂)
      (hres : HasFreeResOfLength m K) :
      HasFreeResOfLength (m + 1) M

/-- A module `M` is pseudo-coherent if it admits a finite free resolution of every length `m`. -/
def IsPseudoCoherentMod {R : CommRingData} (M : ModData R) : Prop :=
  ∀ m : Nat, HasFreeResOfLength m M

/-- Inductive subalgebra of `B` generated by `φ(A)` and finitely many elements `g : Fin r → B`. -/
inductive IsInSubalg {A B : CommRingData} (φ : RingHomData A B) {r : Nat}
    (g : Fin r → B.carrier) : B.carrier → Prop
  | ofBase (a : A.carrier) : IsInSubalg φ g (φ.toFun a)
  | ofGen (i : Fin r) : IsInSubalg φ g (g i)
  | add {x y} : IsInSubalg φ g x → IsInSubalg φ g y → IsInSubalg φ g (B.add x y)
  | mul {x y} : IsInSubalg φ g x → IsInSubalg φ g y → IsInSubalg φ g (B.mul x y)

/-- `B` is a finitely generated `A`-algebra via `φ : A → B`. -/
def IsFiniteTypeAlg {A B : CommRingData} (φ : RingHomData A B) : Prop :=
  ∃ (r : Nat) (g : Fin r → B.carrier), ∀ b, IsInSubalg φ g b

/-- A finite-type Noetherian presentation of `φ : A → B`: a factorization `A ─ι→ P ─π→ B`
    where `P` is a Noetherian finitely generated `A`-algebra and `π` is surjective. -/
def HasFiniteTypeNoetherianPres {A B : CommRingData} (φ : RingHomData A B) : Prop :=
  ∃ (P : CommRingData) (ι : RingHomData A P) (π : RingHomData P B),
    (∀ a, π.toFun (ι.toFun a) = φ.toFun a) ∧
    IsNoetherianRing P ∧
    IsFiniteTypeAlg ι ∧
    (∀ b, ∃ p, π.toFun p = b)

/-- A ring map `φ : A → B` is pseudo-coherent (Stacks Project Tag 0682) if it factors through
    a finite-type `A`-algebra `P` via a surjection `π : P ↠ B` making `B` a pseudo-coherent
    `P`-module. -/
def IsPseudoCoherentMap {A B : CommRingData} (φ : RingHomData A B) : Prop :=
  ∃ (P : CommRingData) (ι : RingHomData A P) (π : RingHomData P B),
    (∀ a, π.toFun (ι.toFun a) = φ.toFun a) ∧
    IsFiniteTypeAlg ι ∧
    (∀ b, ∃ p, π.toFun p = b) ∧
    IsPseudoCoherentMod (restrictMod π)

/-- Finite sum in an `R`-module over `Fin n`. -/
def finSumMod {R : CommRingData} (M : ModData R) : {n : Nat} → (Fin n → M.carrier) → M.carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSumMod M (fun i => f i.succ))

/-- Finite sum in a commutative ring `R` over `Fin n`. -/
def finSumRing (R : CommRingData) : {n : Nat} → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSumRing R (fun i => f i.succ))

/-- Equational criterion for flatness of an `R`-module `M` (Stacks Project Tag 00HK):
    every linear relation `∑ r_i · m_i = 0` factors through a finite tuple `y_j ∈ M`
    and a matrix `a_{i,j} ∈ R` with `m_i = ∑_j a_{i,j} · y_j` and `∑_i r_i · a_{i,j} = 0`. -/
def IsFlatMod {R : CommRingData} (M : ModData R) : Prop :=
  ∀ (n : Nat) (r : Fin n → R.carrier) (m : Fin n → M.carrier),
    finSumMod M (fun i => M.smul (r i) (m i)) = M.zero →
    ∃ (k : Nat) (a : Fin n → Fin k → R.carrier) (y : Fin k → M.carrier),
      (∀ i, m i = finSumMod M (fun j => M.smul (a i j) (y j))) ∧
      (∀ j, finSumRing R (fun i => R.mul (r i) (a i j)) = R.zero)

/-- Finite flat resolution of length `≤ d`: `M` has tor-dimension `≤ d`. -/
inductive HasFlatResOfLength {R : CommRingData} : Nat → ModData R → Prop
  | zero {M : ModData R} (hflat : IsFlatMod M) : HasFlatResOfLength 0 M
  | succ {d : Nat} {M : ModData R} (F : ModData R) (hF : IsFlatMod F)
      (π : ModHomData F M) (hsurj : ∀ m, ∃ x, π.toFun x = m)
      (K : ModData R) (ι : ModHomData K F)
      (hK : ∀ x, π.toFun x = M.zero ↔ ∃ k, ι.toFun k = x)
      (hK_inj : ∀ k₁ k₂, ι.toFun k₁ = ι.toFun k₂ → k₁ = k₂)
      (hres : HasFlatResOfLength d K) :
      HasFlatResOfLength (d + 1) M

/-- Quillen's finite tor dimension: `B` has a finite-length flat resolution over `A`. -/
def HasFiniteTorDim {A B : CommRingData} (φ : RingHomData A B) : Prop :=
  ∃ d : Nat, HasFlatResOfLength d (restrictMod φ)

/-- Stacks Project Tag 0685 perfect morphism: pseudo-coherent AND of finite tor dimension. -/
def IsPerfectMap {A B : CommRingData} (φ : RingHomData A B) : Prop :=
  IsPseudoCoherentMap φ ∧ HasFiniteTorDim φ

/-! ## Section 3: Concrete Noetherian Rings `ℤ` and `ℚ` and Localization `ℤ → ℚ` -/

/-- The commutative ring of integers `ℤ`. -/
def intRing : CommRingData where
  carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Positive-denominator fraction pairs `(num, den)` with `0 < den`. -/
structure RatPre where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Equivalence relation on fraction pairs: `a/b ≈ c/d ↔ a * d = c * b`. -/
def ratEquiv (x y : RatPre) : Prop :=
  x.num * Int.ofNat y.den = y.num * Int.ofNat x.den

/-- Setoid on `RatPre`. -/
def ratSetoid : Setoid RatPre where
  r := ratEquiv
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {x y z} hxy hyz => by
      have h1 : (x.num * Int.ofNat z.den) * Int.ofNat y.den =
                (z.num * Int.ofNat x.den) * Int.ofNat y.den := by
        calc (x.num * Int.ofNat z.den) * Int.ofNat y.den
            = (x.num * Int.ofNat y.den) * Int.ofNat z.den := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat z.den), ← Int.mul_assoc]
          _ = (y.num * Int.ofNat x.den) * Int.ofNat z.den := by rw [hxy]
          _ = (y.num * Int.ofNat z.den) * Int.ofNat x.den := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat x.den), ← Int.mul_assoc]
          _ = (z.num * Int.ofNat y.den) * Int.ofNat x.den := by rw [hyz]
          _ = (z.num * Int.ofNat x.den) * Int.ofNat y.den := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat y.den), ← Int.mul_assoc]
      have hy_ne : Int.ofNat y.den ≠ 0 := by
        intro h0
        have : y.den = 0 := Int.ofNat.inj h0
        have := y.den_pos
        omega
      exact Int.eq_of_mul_eq_mul_right hy_ne h1
  }

/-- Rational numbers `ℚ` as a quotient of `RatPre`. -/
def RatQ : Type := Quotient ratSetoid

/-- Addition on `RatPre`. -/
def ratPreAdd (x y : RatPre) : RatPre :=
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den, x.den * y.den,
    Nat.mul_pos x.den_pos y.den_pos⟩

/-- Negation on `RatPre`. -/
def ratPreNeg (x : RatPre) : RatPre :=
  ⟨-x.num, x.den, x.den_pos⟩

/-- Multiplication on `RatPre`. -/
def ratPreMul (x y : RatPre) : RatPre :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- The commutative ring `ℚ`. -/
def ratRing : CommRingData where
  carrier := RatQ
  zero := Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩
  one := Quotient.mk ratSetoid ⟨1, 1, Nat.zero_lt_one⟩
  add := Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratPreAdd x y)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * Int.ofNat b₁.den + b₁.num * Int.ofNat a₁.den) * Int.ofNat (a₂.den * b₂.den) =
           (a₂.num * Int.ofNat b₂.den + b₂.num * Int.ofNat a₂.den) * Int.ofNat (a₁.den * b₁.den)
    have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
    simp only [hmul, Int.add_mul]
    have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
    have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
    have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
              a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
      calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
          = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
        _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha']
        _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
    have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
              b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
      calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
          = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
        _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb']
        _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
    rw [t1, t2])
  neg := Quotient.lift (fun x => Quotient.mk ratSetoid (ratPreNeg x)) (by
    intro a b hab
    apply Quotient.sound
    change (-a.num) * Int.ofNat b.den = (-b.num) * Int.ofNat a.den
    rw [Int.neg_mul, Int.neg_mul]
    exact congrArg Int.neg hab)
  mul := Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratPreMul x y)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * Int.ofNat (a₂.den * b₂.den) =
           (a₂.num * b₂.num) * Int.ofNat (a₁.den * b₁.den)
    have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
    simp only [hmul]
    have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
    have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
    calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha', hb']
      _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change ((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
            c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (a.den * (b.den * c.den)) =
           (a.num * Int.ofNat (b.den * c.den) +
            (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den) *
           Int.ofNat ((a.den * b.den) * c.den)
    have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
    simp only [hmul, Int.add_mul]
    have t1 : a.num * Int.ofNat b.den * Int.ofNat c.den *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
              a.num * (Int.ofNat b.den * Int.ofNat c.den) *
              (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
    have t2 : b.num * Int.ofNat a.den * Int.ofNat c.den *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
              b.num * Int.ofNat c.den * Int.ofNat a.den *
              (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
    have t3 : c.num * (Int.ofNat a.den * Int.ofNat b.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
              c.num * Int.ofNat b.den * Int.ofNat a.den *
              (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
           (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
    rw [Int.add_comm (a.num * Int.ofNat b.den), Nat.mul_comm b.den a.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change (0 * Int.ofNat a.den + a.num * Int.ofNat 1) * Int.ofNat a.den =
           a.num * Int.ofNat (1 * a.den)
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]
    change (a.num * 1) * Int.ofNat a.den = a.num * Int.ofNat a.den
    rw [Int.mul_one]
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change ((-a.num) * Int.ofNat a.den + a.num * Int.ofNat a.den) * Int.ofNat 1 =
           0 * Int.ofNat (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change (a.num * b.num * c.num) * Int.ofNat (a.den * (b.den * c.den)) =
           (a.num * (b.num * c.num)) * Int.ofNat (a.den * b.den * c.den)
    have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
    simp only [hmul]
    ac_rfl
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change (a.num * b.num) * Int.ofNat (b.den * a.den) =
           (b.num * a.num) * Int.ofNat (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change (1 * a.num) * Int.ofNat a.den = a.num * Int.ofNat (1 * a.den)
    rw [Int.one_mul, Nat.one_mul]
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change (a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den)) *
           Int.ofNat (a.den * b.den * (a.den * c.den)) =
           (a.num * b.num * Int.ofNat (a.den * c.den) +
            a.num * c.num * Int.ofNat (a.den * b.den)) *
           Int.ofNat (a.den * (b.den * c.den))
    have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
    simp only [hmul, Int.mul_add, Int.add_mul]
    have t1 : a.num * (b.num * Int.ofNat c.den) *
              (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
              a.num * b.num * (Int.ofNat a.den * Int.ofNat c.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by ac_rfl
    have t2 : a.num * (c.num * Int.ofNat b.den) *
              (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
              a.num * c.num * (Int.ofNat a.den * Int.ofNat b.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by ac_rfl
    rw [t1, t2]

/-- Canonical ring homomorphism `ℤ → ℚ` (`n ↦ n / 1`). -/
def intToRat : RingHomData intRing ratRing where
  toFun := fun (n : Int) => Quotient.mk ratSetoid ⟨n, 1, Nat.zero_lt_one⟩
  map_zero := rfl
  map_one := rfl
  map_add := fun (a b : Int) => by
    apply Quotient.sound
    change (a + b) * Int.ofNat (1 * 1) = (a * Int.ofNat 1 + b * Int.ofNat 1) * Int.ofNat 1
    change (a + b) * 1 = (a * 1 + b * 1) * 1
    rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
  map_mul := fun (a b : Int) => by
    apply Quotient.sound
    change (a * b) * Int.ofNat (1 * 1) = (a * b) * Int.ofNat 1
    rfl

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (MO 135799 — Quillen's Finite Tor Dimension vs. Stacks Project Perfectness)**:
    1. **Noetherian Pseudo-Coherence (Stacks Project Tag 0682)**:
       - Over any Noetherian ring `P`, every finitely generated `P`-module is pseudo-coherent.
       - Consequently, every ring map `φ : A → B` admitting a finite-type Noetherian presentation
         `A → P ↠ B` is pseudo-coherent (`IsPseudoCoherentMap φ`).
    2. **Positive Answer in Quillen's Setting (Noetherian + Locally of Finite Type / Proper)**:
       - For every ring map `φ : A → B`, `IsPerfectMap φ → HasFiniteTorDim φ`.
       - Whenever `φ : A → B` admits a finite-type Noetherian presentation (e.g., proper or
         quasi-projective over a Noetherian base, with or without ample line bundles),
         **Quillen's finite tor dimension is equivalent to Stacks Project perfectness**:
         `HasFiniteTorDim φ ↔ IsPerfectMap φ`.
    3. **Negative Answer Without Finite Type (Necessity of Pseudo-Coherence)**:
       - Both `ℤ` (`intRing`) and `ℚ` (`ratRing`) are Noetherian rings.
       - The localization `intToRat : ℤ → ℚ` is flat (`IsFlatMod (restrictMod intToRat)`),
         hence has finite tor dimension (`HasFiniteTorDim intToRat`).
       - However, `ℚ` is NOT a finitely generated `ℤ`-algebra (`¬ IsFiniteTypeAlg intToRat`),
         so `intToRat` is NOT pseudo-coherent (`¬ IsPseudoCoherentMap intToRat`) and NOT
         perfect (`¬ IsPerfectMap intToRat`). -/
theorem main :
    -- Part 1: Noetherian pseudo-coherence
    ((∀ (P : CommRingData) (M : ModData P),
        IsNoetherianRing P → IsFinitelyGeneratedMod M → IsPseudoCoherentMod M) ∧
     (∀ (A B : CommRingData) (φ : RingHomData A B),
        HasFiniteTypeNoetherianPres φ → IsPseudoCoherentMap φ)) ∧
    -- Part 2: Positive equivalence under finite-type Noetherian presentation
    ((∀ (A B : CommRingData) (φ : RingHomData A B),
        IsPerfectMap φ → HasFiniteTorDim φ) ∧
     (∀ (A B : CommRingData) (φ : RingHomData A B),
        HasFiniteTypeNoetherianPres φ → (HasFiniteTorDim φ ↔ IsPerfectMap φ))) ∧
    -- Part 3: Concrete Noetherian counterexample `ℤ → ℚ` without finite type
    (IsNoetherianRing intRing ∧
     IsNoetherianRing ratRing ∧
     IsFlatMod (restrictMod intToRat) ∧
     HasFiniteTorDim intToRat ∧
     ¬ IsFiniteTypeAlg intToRat ∧
     ¬ IsPseudoCoherentMap intToRat ∧
     ¬ IsPerfectMap intToRat) := by
  sorry

end OMA.S_mo_135799
