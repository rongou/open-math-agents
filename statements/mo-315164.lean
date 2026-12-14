import Mathlib.Logic.Basic

/-!
# MathOverflow 315164: Spectral sequence for deformations of nilpotent parts of Lie superalgebras

Reference:
- MathOverflow question 315164 ("Deformations of nilpotent parts of superalgebras")
- N. van den Hijligenberg, *Deformations of nilpotent parts of superalgebras*,
  J. Math. Phys. 35, 1427–1441 (1994).

We formalize both questions of MO 315164 for an arbitrary positively graded Lie superalgebra
`L = ⨁_{k ≥ 1} L_{(k)}` over a commutative ring `R` and the weight-`m` adjoint Chevalley–Eilenberg
cochain complex `C^*_{(m)}(L; L)` equipped with the target-degree decreasing filtration `F^p`:

1. **Question 1 (`E_1` page identification)**:
   The full Chevalley–Eilenberg differential `d_CE = d_triv + d_adj` satisfies `d_CE² = 0`,
   preserves `F^p`, with `d_triv(F^p) ⊆ F^p` and `d_adj(F^p) ⊆ F^{p+1}`. Consequently, on the
   associated graded `E_0^{p, •} = F^p / F^{p+1}`, the induced differential `d_0` is purely
   `d_triv`. Whenever `L_{(p + m)}` is finite-rank free of rank `r` over `R`, the `E_1` page
   is explicitly isomorphic (as an `R`-module) to `Fin r → H^n_{(-p)}(L; R)`, realizing
   `E_1^{p, q} ≅ H^{p+q}_{(-p)}(L; R) ⊗_R L_{(p + m)}`.

2. **Question 2 (Explicit algorithmic formulas for `d_1` and higher differentials `d_r`)**:
   Decomposing `d_adj = ∑_{r ≥ 1} δ_r` by the homogeneous degree `r` of the outer bracket entry,
   every cochain `φ ∈ F^p C^n_{(m)}(L; L)` satisfies on tuples of total degree `p + k`:
   `(d_CE φ) = d_triv(φ_k) + ∑_{j=1}^{k} δ_j(φ_{k-j})`, where `φ_i` is the homogeneous
   degree-`(p+i)` component of `φ`. This characterizes `Z_r^{p, q}` (`d_CE φ ∈ F^{p+r}`) by a
   triangular linear system and yields the explicit representative formula
   `d_r([φ]) = [∑_{j=1}^{r} δ_j(φ_{r-j})]` (with `d_1([φ]) = [δ_1(φ_0)]`).

3. **Concrete Neveu–Schwarz witness**:
   Over `ℤ`, the 5-dimensional positively graded truncation `L_1^{NS} / (L_1^{NS})_{≥ 6}`
   (odd generators in degrees `1, 3, 5`; even generators in degrees `2, 4`; brackets
   `[e_1, e_1] = 2 e_2`, `[e_1, e_3] = 2 e_4`, `[e_2, e_3] = -2 e_5`, `[e_4, e_1] = e_5`)
   satisfies all positively graded Lie superalgebra axioms and witnesses both a non-zero
   `d_1` differential on `E_1` (not a `d_0`-coboundary) and a non-zero higher differential `d_3`
   with `d_1 = 0, d_2 = 0`.
-/

namespace OMA.S_mo_315164

/-! ### Commutative rings and modules -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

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
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

def rModSelf (R : CommRingData) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_neg := R.add_neg
  smul_add := R.mul_add
  add_smul := R.add_mul
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

def signSmul {R : CommRingData} (M : RMod R) (b : Bool) (x : M.Carrier) : M.Carrier :=
  if b then M.neg x else x

def modFinSum {R : CommRingData} (M : RMod R) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (f ⟨0, Nat.zero_lt_succ _⟩) (modFinSum M (fun i => f i.succ))

/-! ### Positively graded Lie superalgebras -/

structure PosGradedLieSuperAlg (R : CommRingData) where
  mod : RMod R
  bracket : mod.Carrier → mod.Carrier → mod.Carrier
  IsHom : Nat → Bool → mod.Carrier → Prop
  IsDeg : Int → mod.Carrier → Prop
  hom_zero : ∀ d p, IsHom d p mod.zero
  hom_add : ∀ d p x y, IsHom d p x → IsHom d p y → IsHom d p (mod.add x y)
  hom_neg : ∀ d p x, IsHom d p x → IsHom d p (mod.neg x)
  hom_smul : ∀ d p r x, IsHom d p x → IsHom d p (mod.smul r x)
  deg_zero : ∀ k, IsDeg k mod.zero
  deg_add : ∀ k x y, IsDeg k x → IsDeg k y → IsDeg k (mod.add x y)
  deg_neg : ∀ k x, IsDeg k x → IsDeg k (mod.neg x)
  deg_smul : ∀ k r x, IsDeg k x → IsDeg k (mod.smul r x)
  hom_to_deg : ∀ d p x, IsHom d p x → IsDeg (Int.ofNat d) x
  bracket_add_left : ∀ x y z, bracket (mod.add x y) z = mod.add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (mod.add y z) = mod.add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ r x y, bracket (mod.smul r x) y = mod.smul r (bracket x y)
  bracket_smul_right : ∀ r x y, bracket x (mod.smul r y) = mod.smul r (bracket x y)
  bracket_hom : ∀ d₁ d₂ p₁ p₂ x y,
    IsHom d₁ p₁ x → IsHom d₂ p₂ y → IsHom (d₁ + d₂) (xor p₁ p₂) (bracket x y)
  bracket_deg : ∀ d₁ k₂ p₁ x y,
    IsHom d₁ p₁ x → IsDeg k₂ y → IsDeg (Int.ofNat d₁ + k₂) (bracket x y)
  bracket_skew : ∀ d₁ d₂ p₁ p₂ x y,
    IsHom d₁ p₁ x → IsHom d₂ p₂ y →
    bracket x y = signSmul mod (xor true (p₁ && p₂)) (bracket y x)
  bracket_jacobi : ∀ d₁ d₂ d₃ p₁ p₂ p₃ x y z,
    IsHom d₁ p₁ x → IsHom d₂ p₂ y → IsHom d₃ p₃ z →
    bracket x (bracket y z) =
      mod.add (bracket (bracket x y) z) (signSmul mod (p₁ && p₂) (bracket y (bracket x z)))
  bracket_jacobi_deg : ∀ d₁ d₂ k₃ p₁ p₂ x y z,
    IsHom d₁ p₁ x → IsHom d₂ p₂ y → IsDeg k₃ z →
    bracket x (bracket y z) =
      mod.add (bracket (bracket x y) z) (signSmul mod (p₁ && p₂) (bracket y (bracket x z)))

structure FreeComponent {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Int) (r : Nat) where
  basis : Fin r → L.mod.Carrier
  coord : Fin r → L.mod.Carrier → R.Carrier
  basis_deg : ∀ j, L.IsDeg k (basis j)
  coord_zero : ∀ j, coord j L.mod.zero = R.zero
  coord_add : ∀ j x y, L.IsDeg k x → L.IsDeg k y →
    coord j (L.mod.add x y) = R.add (coord j x) (coord j y)
  coord_neg : ∀ j x, L.IsDeg k x → coord j (L.mod.neg x) = R.neg (coord j x)
  coord_smul : ∀ j c x, L.IsDeg k x → coord j (L.mod.smul c x) = R.mul c (coord j x)
  coord_basis : ∀ i j, coord j (basis i) = if i = j then R.one else R.zero
  expand : ∀ x, L.IsDeg k x → x = modFinSum L.mod (fun j => L.mod.smul (coord j x) (basis j))

/-! ### Homogeneous inputs, tuple operations, and Chevalley–Eilenberg differentials -/

structure HomInput {R : CommRingData} (L : PosGradedLieSuperAlg R) where
  deg : Nat
  deg_pos : 1 ≤ deg
  par : Bool
  val : L.mod.Carrier
  is_hom : L.IsHom deg par val

def homAdd {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (x y : HomInput L) (hd : x.deg = y.deg) (hp : x.par = y.par) : HomInput L where
  deg := x.deg
  deg_pos := x.deg_pos
  par := x.par
  val := L.mod.add x.val y.val
  is_hom := L.hom_add x.deg x.par x.val y.val x.is_hom (hd ▸ hp ▸ y.is_hom)

def homSmul {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (r : R.Carrier) (x : HomInput L) : HomInput L where
  deg := x.deg
  deg_pos := x.deg_pos
  par := x.par
  val := L.mod.smul r x.val
  is_hom := L.hom_smul x.deg x.par r x.val x.is_hom

def homBracket {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (x y : HomInput L) : HomInput L where
  deg := x.deg + y.deg
  deg_pos := Nat.le_trans x.deg_pos (Nat.le_add_right x.deg y.deg)
  par := xor x.par y.par
  val := L.bracket x.val y.val
  is_hom := L.bracket_hom x.deg y.deg x.par y.par x.val y.val x.is_hom y.is_hom

def finSkip {n : Nat} (i : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < i.val then ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

def finRemove {α : Type} {n : Nat} (i : Fin (n + 1)) (xs : Fin (n + 1) → α) : Fin n → α :=
  fun k => xs (finSkip i k)

def finCons {α : Type} {n : Nat} (x : α) (xs : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨k + 1, h⟩ => xs ⟨k, Nat.lt_of_succ_lt_succ h⟩

def finUpdate {α : Type} {n : Nat} (xs : Fin n → α) (i : Fin n) (x : α) : Fin n → α :=
  fun k => if k = i then x else xs k

def finSwapAdj {α : Type} {n : Nat} (xs : Fin n → α) (i : Nat) (hi : i + 1 < n) : Fin n → α :=
  fun k =>
    if k.val = i then xs ⟨i + 1, hi⟩
    else if k.val = i + 1 then xs ⟨i, Nat.lt_of_succ_lt hi⟩
    else xs k

def natFinSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + natFinSum (fun i => f i.succ)

def totalDeg {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) : Nat :=
  natFinSum (fun i => (xs i).deg)

def boolFinXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (boolFinXor (fun i => f i.succ))

def prefixPar {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Nat) : Bool :=
  boolFinXor (fun k : Fin n => if k.val < i then (xs k).par else false)

def pullSignBool {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) : Bool :=
  xor (i.val % 2 == 1) ((xs i).par && prefixPar xs i.val)

def pullPairSignBool {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 1) → HomInput L) (i : Fin (n + 1)) (j' : Fin n) : Bool :=
  xor (pullSignBool xs i) (pullSignBool (finRemove i xs) j')

def IsSuperAltMultilinear {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R)
    {n : Nat} (f : (Fin n → HomInput L) → M.Carrier) : Prop :=
  (∀ (xs : Fin n → HomInput L) (i : Fin n) (x y : HomInput L) (hd : x.deg = y.deg) (hp : x.par = y.par),
    f (finUpdate xs i (homAdd L x y hd hp)) = M.add (f (finUpdate xs i x)) (f (finUpdate xs i y))) ∧
  (∀ (xs : Fin n → HomInput L) (i : Fin n) (r : R.Carrier) (x : HomInput L),
    f (finUpdate xs i (homSmul L r x)) = M.smul r (f (finUpdate xs i x))) ∧
  (∀ (xs : Fin n → HomInput L) (i : Nat) (hi : i + 1 < n),
    f (finSwapAdj xs i hi) =
      signSmul M (xor true ((xs ⟨i, Nat.lt_of_succ_lt hi⟩).par && (xs ⟨i + 1, hi⟩).par)) (f xs))

def IsScalarCochain {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (f : (Fin n → HomInput L) → R.Carrier) : Prop :=
  IsSuperAltMultilinear L (rModSelf R) f ∧
  (∀ xs, totalDeg xs ≠ p → f xs = R.zero)

def IsAdjCochain {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) : Prop :=
  IsSuperAltMultilinear L L.mod f ∧
  (∀ xs, L.IsDeg (Int.ofNat (totalDeg xs) + m) (f xs))

def dTrivRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) :
    {n : Nat} → ((Fin n → HomInput L) → M.Carrier) → (Fin (n + 1) → HomInput L) → M.Carrier
  | 0, _, _ => M.zero
  | m + 1, f, xs =>
      M.neg (modFinSum M (fun i : Fin (m + 2) =>
        modFinSum M (fun j' : Fin (m + 1) =>
          if i.val ≤ j'.val then
            signSmul M (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else M.zero)))

def dAdjRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) : (Fin (n + 1) → HomInput L) → L.mod.Carrier :=
  fun xs =>
    modFinSum L.mod (fun i : Fin (n + 1) =>
      signSmul L.mod (pullSignBool xs i)
        (L.bracket (xs i).val (f (finRemove i xs))))

def dAdjDegRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (r : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) : (Fin (n + 1) → HomInput L) → L.mod.Carrier :=
  fun xs =>
    modFinSum L.mod (fun i : Fin (n + 1) =>
      if (xs i).deg = r then
        signSmul L.mod (pullSignBool xs i)
          (L.bracket (xs i).val (f (finRemove i xs)))
      else L.mod.zero)

def dCERaw {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) : (Fin (n + 1) → HomInput L) → L.mod.Carrier :=
  fun xs => L.mod.add (dTrivRaw L L.mod f xs) (dAdjRaw L f xs)

def homPartRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) : (Fin n → HomInput L) → L.mod.Carrier :=
  fun xs => if totalDeg xs = k then f xs else L.mod.zero

/-! ### Filtration, scalar cohomology `H^n_{(-p)}(L; R)`, and spectral sequence page `E_1` -/

def InFilt {R : CommRingData} (L : PosGradedLieSuperAlg R) (p : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) : Prop :=
  ∀ xs, totalDeg xs < p → f xs = L.mod.zero

def ScalarCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat) : Type :=
  { f : (Fin n → HomInput L) → R.Carrier //
      IsScalarCochain L p n f ∧ dTrivRaw L (rModSelf R) f = fun _ => R.zero }

def ScalarCohRel {R : CommRingData} (L : PosGradedLieSuperAlg R) (p : Nat) :
    {n : Nat} → ScalarCocycle L p n → ScalarCocycle L p n → Prop
  | 0, f, g => f.1 = g.1
  | k + 1, f, g =>
      ∃ h : (Fin k → HomInput L) → R.Carrier,
        IsScalarCochain L p k h ∧
        ∀ xs, f.1 xs = R.add (g.1 xs) (dTrivRaw L (rModSelf R) h xs)

def ScalarCoh {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat) : Type :=
  Quot (ScalarCohRel L p (n := n))

def E1Cocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat) : Type :=
  { f : (Fin n → HomInput L) → L.mod.Carrier //
      IsAdjCochain L m n f ∧ InFilt L p f ∧ InFilt L (p + 1) (dCERaw L f) }

def E1CohRel {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p : Nat) :
    {n : Nat} → E1Cocycle L m p n → E1Cocycle L m p n → Prop
  | 0, f, g => ∀ xs, totalDeg xs = p → f.1 xs = g.1 xs
  | k + 1, f, g =>
      ∃ h : (Fin k → HomInput L) → L.mod.Carrier,
        IsAdjCochain L m k h ∧ InFilt L p h ∧
        ∀ xs, totalDeg xs = p → f.1 xs = L.mod.add (g.1 xs) (dCERaw L h xs)

def E1Term {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat) : Type :=
  Quot (E1CohRel L m p (n := n))

/-! ### Main theorem statement -/

theorem main :
    -- Part 1 (Question 1): Full Chevalley-Eilenberg complex, target-degree filtration, and E_1 page
    (∀ (R : CommRingData) (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat),
      (∀ f, IsScalarCochain L p n f →
        IsScalarCochain L p (n + 1) (dTrivRaw L (rModSelf R) f) ∧
        dTrivRaw L (rModSelf R) (dTrivRaw L (rModSelf R) f) = fun _ => R.zero) ∧
      (∀ f, IsAdjCochain L m n f →
        IsAdjCochain L m (n + 1) (dTrivRaw L L.mod f) ∧
        IsAdjCochain L m (n + 1) (dAdjRaw L f) ∧
        IsAdjCochain L m (n + 1) (dCERaw L f) ∧
        dTrivRaw L L.mod (dTrivRaw L L.mod f) = (fun _ => L.mod.zero) ∧
        dCERaw L (dCERaw L f) = fun _ => L.mod.zero) ∧
      (∀ (f : (Fin n → HomInput L) → L.mod.Carrier), InFilt L p f →
        InFilt L p (dTrivRaw L L.mod f) ∧
        InFilt L (p + 1) (dAdjRaw L f) ∧
        InFilt L p (dCERaw L f)) ∧
      (∀ (r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r),
        ∃ (toFun : E1Term L m p n → (Fin r → ScalarCoh L p n))
          (invFun : (Fin r → ScalarCoh L p n) → E1Term L m p n),
          (∀ x, invFun (toFun x) = x) ∧
          (∀ y, toFun (invFun y) = y) ∧
          (∀ (f : E1Cocycle L m p n) (j : Fin r),
            ∃ (c : ScalarCocycle L p n),
              toFun (Quot.mk _ f) j = Quot.mk _ c ∧
              ∀ xs, c.1 xs = if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero))) ∧
    -- Part 2 (Question 2): Homogeneous degree decomposition of d_CE and explicit d_1 / d_r formulas
    (∀ (R : CommRingData) (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat) (f : (Fin n → HomInput L) → L.mod.Carrier),
      IsAdjCochain L m n f → InFilt L p f →
      (∀ (k : Nat) (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
        dCERaw L f xs =
          L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
            (modFinSum L.mod (fun j : Fin k =>
              dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs))) ∧
      (∀ (r : Nat),
        InFilt L (p + r) (dCERaw L f) ↔
          ∀ (k : Nat), k < r → ∀ (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
            L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
              (modFinSum L.mod (fun j : Fin k =>
                dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) = L.mod.zero) ∧
      (∀ (r : Nat), 1 ≤ r → InFilt L (p + r) (dCERaw L f) →
        (∀ xs, totalDeg xs = p + r → homPartRaw L (p + r) f = (fun _ => L.mod.zero) →
          dCERaw L f xs =
            modFinSum L.mod (fun j : Fin r =>
              dAdjDegRaw L (j.val + 1) (homPartRaw L (p + r - (j.val + 1)) f) xs)) ∧
        dTrivRaw L L.mod (homPartRaw L (p + r) (dCERaw L f)) = fun _ => L.mod.zero)) ∧
    -- Part 3: Concrete 5-dimensional truncated Neveu-Schwarz superalgebra L_1^{NS} / (L_1^{NS})_{≥ 6}
    (∃ (R : CommRingData) (L : PosGradedLieSuperAlg R)
       (e₁ e₂ e₃ e₄ e₅ : HomInput L),
      e₁.deg = 1 ∧ e₁.par = true ∧
      e₂.deg = 2 ∧ e₂.par = false ∧
      e₃.deg = 3 ∧ e₃.par = true ∧
      e₄.deg = 4 ∧ e₄.par = false ∧
      e₅.deg = 5 ∧ e₅.par = true ∧
      e₅.val ≠ L.mod.zero ∧
      L.bracket e₁.val e₁.val = L.mod.add e₂.val e₂.val ∧
      L.bracket e₁.val e₃.val = L.mod.add e₄.val e₄.val ∧
      L.bracket e₂.val e₃.val = L.mod.neg (L.mod.add e₅.val e₅.val) ∧
      L.bracket e₄.val e₁.val = e₅.val ∧
      (∃ (ψ : (Fin 1 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 1 1 ψ ∧ InFilt L 3 ψ ∧ InFilt L 4 (dCERaw L ψ) ∧
        dAdjDegRaw L 1 ψ (finCons e₁ (fun _ => e₃)) = L.mod.neg e₅.val ∧
        L.mod.neg e₅.val ≠ L.mod.zero ∧
        (∀ h : (Fin 1 → HomInput L) → L.mod.Carrier,
          IsAdjCochain L 1 1 h → InFilt L 4 h →
          dCERaw L h (finCons e₁ (fun _ => e₃)) ≠ dCERaw L ψ (finCons e₁ (fun _ => e₃)))) ∧
      (∃ (η : (Fin 0 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 2 0 η ∧ InFilt L 0 η ∧ InFilt L 3 (dCERaw L η) ∧
        dAdjDegRaw L 3 η (fun _ => e₃) = L.mod.add e₅.val e₅.val ∧
        L.mod.add e₅.val e₅.val ≠ L.mod.zero)) := by
  sorry

end OMA.S_mo_315164
