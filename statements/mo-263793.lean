import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_263793

/-!
# The non-curvilinear locus in Hilb^4(C^2) (mo-263793)

We formalize the punctual Hilbert scheme H_n^0(K^2) of colength-n subschemes supported
at the origin in A^2_K over any field K of characteristic != 2, its non-curvilinear locus
Y_n = H_n^0 \ C_n^0, and the complete description of Y_n for n = 1, 2, 3, 4 and general n >= 4:
1. Y_1 = empty, Y_2 = empty, and Y_3 consists of the single point m^2 = (x^2, xy, y^2).
2. Canonical bijection Y_4 ≃ P^2(K) sending [a : b : c] to
   I_{[a:b:c]} = m^3 + { p x^2 + q xy + r y^2 : a p + b q + c r = 0 }.
3. Exact stratification of Y_4 ≃ P^2(K) by the smooth conic C = { a c = b^2 } ≃ P^1(K)
   (via the Veronese embedding [u : v] |-> [u^2 : u v : v^2]):
   - Every point on C has quotient algebra isomorphic to A_2 = K[x,y]/(x^3, xy, y^2)
     (non-Gorenstein, socle dimension 2);
   - Every point off C is Gorenstein (socle dimension 1), and its quotient algebra is
     isomorphic to A_1 = K[x,y]/(x^2, y^2) iff b^2 - a c is a nonzero square in K
     (hence for every point of P^2 \ C over an algebraically closed field such as C);
   - A_1 is never isomorphic to A_2 as a K-algebra.
4. For every n >= 4, an explicit injective (n - 2)-parameter family of non-curvilinear
   ideals in Y_n (matching codimension 1 in the (n - 1)-dimensional H_n^0), with exact
   Gorenstein (socle dim 1) vs non-Gorenstein (socle dim 2) stratification and exact
   compatibility with the affine chart a = 1 of Y_4 at n = 4.
5. Non-degenerate concrete field witness F_5 (with char != 2).
-/

/-- A constructive field with decidable equality and characteristic != 2. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ x, x ≠ zero → mul x (inv x) = one
  inv_zero : inv zero = zero
  two_ne_zero : add one one ≠ zero

/-- Subtraction in a FieldData. -/
def fSub {K : Type} (F : FieldData K) (x y : K) : K :=
  F.add x (F.neg y)

/-- Finite sum over 0, ..., m - 1 in a FieldData. -/
def natSum {K : Type} (F : FieldData K) : Nat → (Nat → K) → K
  | 0, _ => F.zero
  | m + 1, g => F.add (natSum F m g) (g m)

/-- The truncated bivariate polynomial ring R_N = K[x, y] / (x, y)^N. -/
structure TruncPoly {K : Type} (F : FieldData K) (N : Nat) where
  coeff : Nat → Nat → K
  zero_above : ∀ i j, N ≤ i + j → coeff i j = F.zero

/-- Zero polynomial in R_N. -/
def tpZero {K : Type} (F : FieldData K) (N : Nat) : TruncPoly F N where
  coeff := fun _ _ => F.zero
  zero_above := fun _ _ _ => rfl

/-- Unit polynomial 1 in R_N (for N >= 1). -/
def tpOne {K : Type} (F : FieldData K) (N : Nat) : TruncPoly F N where
  coeff := fun i j => if i = 0 ∧ j = 0 ∧ 0 < N then F.one else F.zero
  zero_above := fun i j hij => by
    split
    · rename_i h; omega
    · rfl

/-- Addition in R_N. -/
def tpAdd {K : Type} (F : FieldData K) (N : Nat) (f g : TruncPoly F N) : TruncPoly F N where
  coeff := fun i j => F.add (f.coeff i j) (g.coeff i j)
  zero_above := fun i j hij => by rw [f.zero_above i j hij, g.zero_above i j hij, F.zero_add]

/-- Negation in R_N. -/
def tpNeg {K : Type} (F : FieldData K) (N : Nat) (f : TruncPoly F N) : TruncPoly F N where
  coeff := fun i j => F.neg (f.coeff i j)
  zero_above := fun i j hij => by
    rw [f.zero_above i j hij]
    have h := F.add_left_neg F.zero
    rw [F.add_comm, F.zero_add] at h
    exact h

/-- Subtraction in R_N. -/
def tpSub {K : Type} (F : FieldData K) (N : Nat) (f g : TruncPoly F N) : TruncPoly F N :=
  tpAdd F N f (tpNeg F N g)

/-- Scalar multiplication in R_N. -/
def tpSmul {K : Type} (F : FieldData K) (N : Nat) (c : K) (f : TruncPoly F N) : TruncPoly F N where
  coeff := fun i j => F.mul c (f.coeff i j)
  zero_above := fun i j hij => by
    rw [f.zero_above i j hij]
    have h := F.left_distrib c F.zero F.zero
    rw [F.zero_add] at h
    have h1 := congrArg (F.add (F.neg (F.mul c F.zero))) h
    rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
    exact h1.symm

/-- Truncated polynomial multiplication in R_N = K[x, y] / m^N. -/
def tpMul {K : Type} (F : FieldData K) (N : Nat) (f g : TruncPoly F N) : TruncPoly F N where
  coeff := fun i j =>
    if i + j < N then
      natSum F (i + 1) (fun a =>
        natSum F (j + 1) (fun b => F.mul (f.coeff a b) (g.coeff (i - a) (j - b))))
    else F.zero
  zero_above := fun i j hij => by
    split
    · omega
    · rfl

/-- Vector operations on K^n. -/
def vecZero {K : Type} (F : FieldData K) (n : Nat) : Fin n → K := fun _ => F.zero

def vecAdd {K : Type} (F : FieldData K) {n : Nat} (u v : Fin n → K) : Fin n → K :=
  fun i => F.add (u i) (v i)

def vecSmul {K : Type} (F : FieldData K) {n : Nat} (c : K) (u : Fin n → K) : Fin n → K :=
  fun i => F.mul c (u i)

/-- A colength-n ideal supported at the origin in A^2_K, represented in R_{max n 2}. -/
structure PunctualIdeal {K : Type} (F : FieldData K) (n : Nat) where
  mem : TruncPoly F (max n 2) → Prop
  zero_mem : mem (tpZero F (max n 2))
  add_mem : ∀ f g, mem f → mem g → mem (tpAdd F (max n 2) f g)
  smul_mem : ∀ c f, mem f → mem (tpSmul F (max n 2) c f)
  mul_mem : ∀ r f, mem f → mem (tpMul F (max n 2) r f)
  in_max : ∀ f, mem f → f.coeff 0 0 = F.zero
  colength :
    ∃ π : TruncPoly F (max n 2) → (Fin n → K),
      (∀ f g, π (tpAdd F (max n 2) f g) = vecAdd F (π f) (π g)) ∧
      (∀ c f, π (tpSmul F (max n 2) c f) = vecSmul F c (π f)) ∧
      (∀ f, mem f ↔ π f = vecZero F n) ∧
      (∀ v : Fin n → K, ∃ f, π f = v)

/-- Extensional equality of punctual ideals. -/
def IdealEq {K : Type} (F : FieldData K) (n : Nat) (I J : PunctualIdeal F n) : Prop :=
  ∀ f, I.mem f ↔ J.mem f

/-- An ideal I supported at the origin is non-curvilinear iff I subseteq m^2. -/
def IsNonCurvilinear {K : Type} (F : FieldData K) (n : Nat) (I : PunctualIdeal F n) : Prop :=
  ∀ f, I.mem f → f.coeff 1 0 = F.zero ∧ f.coeff 0 1 = F.zero

/-- The non-curvilinear locus Y_n = H_n^0 \ C_n^0 as a quotient by extensional ideal equality. -/
def NonCurvilinearLocus {K : Type} (F : FieldData K) (n : Nat) : Type :=
  Quot (fun (I J : { I : PunctualIdeal F n // IsNonCurvilinear F n I }) => IdealEq F n I.1 J.1)

/-- An element f in R_{max n 2} lies in the socle of R / I iff m * f subseteq I. -/
def InSocle {K : Type} (F : FieldData K) (n : Nat) (I : PunctualIdeal F n)
    (f : TruncPoly F (max n 2)) : Prop :=
  ∀ g, g.coeff 0 0 = F.zero → I.mem (tpMul F (max n 2) g f)

/-- The quotient algebra R / I has 1-dimensional socle (Gorenstein). -/
def SocleDimOne {K : Type} (F : FieldData K) (n : Nat) (I : PunctualIdeal F n) : Prop :=
  ∃ s, ¬ I.mem s ∧ InSocle F n I s ∧
    ∀ f, InSocle F n I f → ∃ c, I.mem (tpSub F (max n 2) f (tpSmul F (max n 2) c s))

/-- The quotient algebra R / I has 2-dimensional socle (non-Gorenstein). -/
def SocleDimTwo {K : Type} (F : FieldData K) (n : Nat) (I : PunctualIdeal F n) : Prop :=
  ∃ s1 s2, InSocle F n I s1 ∧ InSocle F n I s2 ∧
    (∀ c1 c2,
      I.mem (tpAdd F (max n 2) (tpSmul F (max n 2) c1 s1) (tpSmul F (max n 2) c2 s2)) →
      c1 = F.zero ∧ c2 = F.zero) ∧
    (∀ f, InSocle F n I f →
      ∃ c1 c2,
        I.mem (tpSub F (max n 2) f
          (tpAdd F (max n 2) (tpSmul F (max n 2) c1 s1) (tpSmul F (max n 2) c2 s2))))

/-- A K-algebra isomorphism between quotient algebras R_{max n 2}/I and R_{max n 2}/J. -/
structure AlgIso {K : Type} (F : FieldData K) (n : Nat)
    (I J : PunctualIdeal F n) where
  toFun : TruncPoly F (max n 2) → TruncPoly F (max n 2)
  invFun : TruncPoly F (max n 2) → TruncPoly F (max n 2)
  map_mem : ∀ f, I.mem f → J.mem (toFun f)
  inv_mem : ∀ g, J.mem g → I.mem (invFun g)
  left_inv : ∀ f, I.mem (tpSub F (max n 2) (invFun (toFun f)) f)
  right_inv : ∀ g, J.mem (tpSub F (max n 2) (toFun (invFun g)) g)
  map_one : J.mem (tpSub F (max n 2) (toFun (tpOne F (max n 2))) (tpOne F (max n 2)))
  map_add : ∀ f g,
    J.mem (tpSub F (max n 2) (toFun (tpAdd F (max n 2) f g))
      (tpAdd F (max n 2) (toFun f) (toFun g)))
  map_smul : ∀ c f,
    J.mem (tpSub F (max n 2) (toFun (tpSmul F (max n 2) c f))
      (tpSmul F (max n 2) c (toFun f)))
  map_mul : ∀ f g,
    J.mem (tpSub F (max n 2) (toFun (tpMul F (max n 2) f g))
      (tpMul F (max n 2) (toFun f) (toFun g)))

/-- Projective line P^1(K) = (K^2 \ {0}) / K^x. -/
abbrev NonzeroVec2 {K : Type} (F : FieldData K) : Type :=
  { v : K × K // v.1 ≠ F.zero ∨ v.2 ≠ F.zero }

def Proj1Rel {K : Type} (F : FieldData K) (u v : NonzeroVec2 F) : Prop :=
  ∃ t : K, t ≠ F.zero ∧ u.1.1 = F.mul t v.1.1 ∧ u.1.2 = F.mul t v.1.2

def Proj1 {K : Type} (F : FieldData K) : Type :=
  Quot (Proj1Rel F)

/-- Projective plane P^2(K) = (K^3 \ {0}) / K^x. -/
abbrev NonzeroVec3 {K : Type} (F : FieldData K) : Type :=
  { v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero }

def Proj2Rel {K : Type} (F : FieldData K) (u v : NonzeroVec3 F) : Prop :=
  ∃ t : K, t ≠ F.zero ∧
    u.1.1 = F.mul t v.1.1 ∧ u.1.2.1 = F.mul t v.1.2.1 ∧ u.1.2.2 = F.mul t v.1.2.2

def Proj2 {K : Type} (F : FieldData K) : Type :=
  Quot (Proj2Rel F)

/-- Predicate for the smooth conic C = { a c = b^2 } in P^2(K) on homogeneous representatives. -/
def OnConicVec {K : Type} (F : FieldData K) (v : NonzeroVec3 F) : Prop :=
  F.mul v.1.1 v.1.2.2 = F.mul v.1.2.1 v.1.2.1

/-- Veronese embedding P^1(K) -> P^2(K), [u : v] |-> [u^2 : u v : v^2]. -/
def veroneseVec {K : Type} (F : FieldData K) (v : NonzeroVec2 F) : NonzeroVec3 F :=
  ⟨(F.mul v.1.1 v.1.1, F.mul v.1.1 v.1.2, F.mul v.1.2 v.1.2), by
    cases v.2 with
    | inl h1 =>
      left
      intro hsq
      have h := congrArg (F.mul (F.inv v.1.1)) hsq
      have hm0 : F.mul (F.inv v.1.1) F.zero = F.zero := by
        have hd := F.left_distrib (F.inv v.1.1) F.zero F.zero
        rw [F.zero_add] at hd
        have h2 := congrArg (F.add (F.neg (F.mul (F.inv v.1.1) F.zero))) hd
        rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
        exact h2.symm
      rw [← F.mul_assoc, F.mul_comm (F.inv v.1.1) v.1.1, F.mul_inv_cancel v.1.1 h1,
        F.one_mul, hm0] at h
      exact h1 h
    | inr h2 =>
      right; right
      intro hsq
      have h := congrArg (F.mul (F.inv v.1.2)) hsq
      have hm0 : F.mul (F.inv v.1.2) F.zero = F.zero := by
        have hd := F.left_distrib (F.inv v.1.2) F.zero F.zero
        rw [F.zero_add] at hd
        have h3 := congrArg (F.add (F.neg (F.mul (F.inv v.1.2) F.zero))) hd
        rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h3
        exact h3.symm
      rw [← F.mul_assoc, F.mul_comm (F.inv v.1.2) v.1.2, F.mul_inv_cancel v.1.2 h2,
        F.one_mul, hm0] at h
      exact h2 h⟩

/-- The smooth conic locus C = { [a:b:c] in P^2(K) : a c = b^2 }. -/
def ConicLocus {K : Type} (F : FieldData K) : Type :=
  Quot (fun (u v : { w : NonzeroVec3 F // OnConicVec F w }) => Proj2Rel F u.1 v.1)

/-- The canonical membership predicate for the unique non-curvilinear ideal m^2 in H_3^0. -/
def mSq3Mem {K : Type} (F : FieldData K) (f : TruncPoly F (max 3 2)) : Prop :=
  f.coeff 0 0 = F.zero ∧ f.coeff 1 0 = F.zero ∧ f.coeff 0 1 = F.zero

/-- The canonical membership predicate for I_{[a:b:c]} in H_4^0:
    f in m^2 and a * f(2,0) + b * f(1,1) + c * f(0,2) = 0. -/
def idealABCMem {K : Type} (F : FieldData K) (v : NonzeroVec3 F)
    (f : TruncPoly F (max 4 2)) : Prop :=
  f.coeff 0 0 = F.zero ∧ f.coeff 1 0 = F.zero ∧ f.coeff 0 1 = F.zero ∧
    F.add (F.add (F.mul v.1.1 (f.coeff 2 0)) (F.mul v.1.2.1 (f.coeff 1 1)))
      (F.mul v.1.2.2 (f.coeff 0 2)) = F.zero

/-- Homogeneous representative for A_1 = K[x,y]/(x^2, y^2), namely [0 : 1 : 0]. -/
def vecA1 {K : Type} (F : FieldData K) : NonzeroVec3 F :=
  ⟨(F.zero, F.one, F.zero), Or.inr (Or.inl F.zero_ne_one.symm)⟩

/-- Homogeneous representative for A_2 = K[x,y]/(x^3, xy, y^2), namely [1 : 0 : 0]. -/
def vecA2 {K : Type} (F : FieldData K) : NonzeroVec3 F :=
  ⟨(F.one, F.zero, F.zero), Or.inl F.zero_ne_one.symm⟩

/-- Coefficient of x^k in (sum_{r=0}^{n-4} v_r x^{r+1})^j modulo x^{n-1} for the
    general (n-2)-parameter non-curvilinear family I(u, v) in Y_n (n >= 4). -/
def polyPowCoeff {K : Type} (F : FieldData K) (n : Nat) (v : Fin (n - 3) → K) :
    Nat → Nat → K
  | 0, k => if k = 0 then F.one else F.zero
  | j + 1, k =>
    natSum F (n - 3) (fun r =>
      if h : r < n - 3 ∧ r + 1 ≤ k then
        F.mul (v ⟨r, h.1⟩) (polyPowCoeff F n v j (k - (r + 1)))
      else F.zero)

/-- Normal-form coefficient of x^k (for 1 <= k <= n - 2) in the quotient algebra
    A(u, v) = K[x, y] / (x y - x P(x), y^2 - P(x)^2 - u x^{n-2}, x^{n-1}),
    where P(x) = sum_{r=0}^{n-4} v_r x^{r+1}. -/
def familyEvalX {K : Type} (F : FieldData K) (n : Nat) (u : K) (v : Fin (n - 3) → K)
    (f : TruncPoly F (max n 2)) (k : Nat) : K :=
  F.add
    (natSum F (k + 1) (fun j =>
      natSum F (k + 1) (fun i =>
        if i + j ≥ 1 ∧ i + j < n ∧ (i ≥ 1 ∨ j ≥ 2) then
          F.mul (f.coeff i j) (polyPowCoeff F n v j (k - i))
        else F.zero)))
    (if k = n - 2 then F.mul u (f.coeff 0 2) else F.zero)

/-- Membership predicate for the explicit (n-2)-parameter ideal I(u, v) in Y_n (n >= 4). -/
def familyMem {K : Type} (F : FieldData K) (n : Nat) (u : K) (v : Fin (n - 3) → K)
    (f : TruncPoly F (max n 2)) : Prop :=
  f.coeff 0 0 = F.zero ∧ f.coeff 0 1 = F.zero ∧
    ∀ k : Nat, 1 ≤ k → k ≤ n - 2 → familyEvalX F n u v f k = F.zero

/-- Concrete finite field F_5 (with char = 5 != 2) witnessing non-degeneracy of FieldData. -/
def f5Data : FieldData (Fin 5) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.1 + b.1) % 5, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(5 - a.1) % 5, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.1 * b.1) % 5, Nat.mod_lt _ (by omega)⟩
  inv := fun a =>
    match a.1 with
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨2, by omega⟩
    | 4 => ⟨4, by omega⟩
    | _ => ⟨0, by omega⟩
  decEq := inferInstance
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide
  two_ne_zero := by decide

/-- Main theorem for mo-263793: complete description of the non-curvilinear locus
    Y_n = H_n^0 \ C_n^0 in the punctual Hilbert scheme of A^2_K for n = 1, 2, 3, 4
    and general n >= 4. -/
theorem main :
    (∀ {K : Type} (F : FieldData K),
      -- Part 1: Y_1 = empty, Y_2 = empty, and Y_3 = { m^2 } is a unique point
      (NonCurvilinearLocus F 1 → False) ∧
      (NonCurvilinearLocus F 2 → False) ∧
      (∃ (m3 : PunctualIdeal F 3) (hm3 : IsNonCurvilinear F 3 m3),
        (∀ f, m3.mem f ↔ mSq3Mem F f) ∧
        ∀ x : NonCurvilinearLocus F 3,
          x = Quot.mk _ ⟨m3, hm3⟩) ∧
      -- Part 2: Y_4 ≃ P^2(K) with exact two-orbit stratification by the smooth conic C ≃ P^1(K)
      (∃ (mkI : NonzeroVec3 F → PunctualIdeal F 4)
         (hmkI : ∀ v, IsNonCurvilinear F 4 (mkI v))
         (e : NonCurvilinearLocus F 4 ≃ Proj2 F)
         (eC : Proj1 F ≃ ConicLocus F),
        (∀ v f, (mkI v).mem f ↔ idealABCMem F v f) ∧
        (∀ v, e (Quot.mk _ ⟨mkI v, hmkI v⟩) = Quot.mk (Proj2Rel F) v) ∧
        (∀ u : NonzeroVec2 F,
          eC (Quot.mk (Proj1Rel F) u) =
            Quot.mk _ ⟨veroneseVec F u, by
              unfold OnConicVec veroneseVec
              dsimp only
              rw [F.mul_assoc, ← F.mul_assoc u.1.1 u.1.2 u.1.2,
                F.mul_comm (F.mul u.1.1 u.1.2) u.1.2, ← F.mul_assoc]⟩) ∧
        (AlgIso F 4 (mkI (vecA1 F)) (mkI (vecA2 F)) → False) ∧
        (∀ v : NonzeroVec3 F,
          (¬ OnConicVec F v ↔ SocleDimOne F 4 (mkI v)) ∧
          (OnConicVec F v ↔ SocleDimTwo F 4 (mkI v)) ∧
          (OnConicVec F v ↔ Nonempty (AlgIso F 4 (mkI v) (mkI (vecA2 F)))) ∧
          ((∃ s : K, s ≠ F.zero ∧ F.mul s s = fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul v.1.1 v.1.2.2)) ↔
            Nonempty (AlgIso F 4 (mkI v) (mkI (vecA1 F)))))) ∧
      -- Part 3: General n >= 4: explicit injective (n-2)-parameter family in Y_n with
      -- Gorenstein/non-Gorenstein dichotomy and compatibility with Y_4 at n = 4
      (∀ (n : Nat) (_ : 4 ≤ n),
        ∃ fam : K → (Fin (n - 3) → K) → PunctualIdeal F n,
          (∀ u v f, (fam u v).mem f ↔ familyMem F n u v f) ∧
          (∀ u v, IsNonCurvilinear F n (fam u v)) ∧
          (∀ u1 v1 u2 v2, IdealEq F n (fam u1 v1) (fam u2 v2) → u1 = u2 ∧ v1 = v2) ∧
          (∀ u v,
            (u ≠ F.zero ↔ SocleDimOne F n (fam u v)) ∧
            (u = F.zero ↔ SocleDimTwo F n (fam u v)))) ∧
      (∀ (u : K) (v : Fin 1 → K) (f : TruncPoly F (max 4 2)),
        familyMem F 4 u v f ↔
          idealABCMem F ⟨(F.one, v ⟨0, by omega⟩, F.add (F.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩)) u),
            Or.inl F.zero_ne_one.symm⟩ f)) ∧
    -- Part 4: Non-degenerate concrete field witness F_5
    (f5Data.add f5Data.one f5Data.one ≠ f5Data.zero) := by
  sorry

end OMA.S_mo_263793
