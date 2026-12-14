import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_314170

/-!
# Cohomology of Toric Blowup of C^n / G (MathOverflow 314170)

Let n >= 2, p be a prime, and G = Z / pZ act linearly on C^n with 0 as the unique
fixed point, so a generator acts as diag(zeta^{a_0}, ..., zeta^{a_{n-1}}) with
p not dividing a_i for all i. We formalize:
1. The exact toric lattice N = Z^n + Z * (a / p), dual lattice M, maximal cone
   sublattices L_j of the star subdivision Sigma_v, canonical index isomorphisms
   N / L_j ≃ Fin (a_j), and the smoothness criterion (smooth iff all a_j = 1).
2. The exact multivariate homogeneous Danilov-Jurkiewicz Stanley-Reisner ring
   A^k(Sigma_v) = Z[x_0, ..., x_{n-1}, y]_k / (I_SR + J_lin)_k, with canonical
   evaluation map Phi(x_i) = a_i * t, Phi(y) = -p * t:
   - For all 0 <= k <= n - 1: A^k(Sigma_v) ≃ Z canonically and is torsion-free.
   - For all k >= n: A^k(Sigma_v) ≃ Fin (prod a_i) canonically, vanishing iff
     all a_i = 1 and exhibiting explicit 2-torsion at k = 3 for (n, p, a) = (3, 3, (1, 1, 2)).
3. Kawasaki's integral cohomology ring H^{2*}(P(a_0, ..., a_{n-1}), Z) with exact
   structure constants l_k(a) = lcm_{|S|=k} prod_{i in S} a_i, divisibility
   l_{j+k} | l_j * l_k, commutative associative unital ring structure, canonical
   injective graded ring embedding into Z[t]/(t^n), smoothness characterization,
   and explicit non-smooth witness P(1, 1, 2) where gamma_1^2 = 2 * gamma_2.
-/

/-- Finite sum of integers indexed by Fin n. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Finite sum of natural numbers indexed by Fin n. -/
def finNatSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finNatSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Finite product of natural numbers indexed by Fin n. -/
def finNatProd : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => finNatProd (fun i => f i.castSucc) * f (Fin.last _)

/-- Primality of a natural number. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Toric quotient data for C^n / G where G has prime order p and 0 is the unique fixed point. -/
structure ToricQuotientData where
  n : Nat
  hn : 2 ≤ n
  p : Nat
  hp : IsPrimeNat p
  a : Fin n → Nat
  ha_pos : ∀ i : Fin n, 0 < a i
  ha_ndvd : ∀ i : Fin n, ¬ (p ∣ a i)

/-- Product of all weights a_0 * ... * a_{n-1}. -/
def prodWeights (D : ToricQuotientData) : Nat :=
  finNatProd D.a

/-- Scaled toric lattice p * N = p * Z^n + Z * a inside Z^n. -/
def InScaledLattice (D : ToricQuotientData) (u : Fin D.n → Int) : Prop :=
  ∃ c : Int, ∀ i : Fin D.n, (D.p : Int) ∣ (u i - c * (D.a i : Int))

/-- Dual lattice M = { m in Z^n : p | sum_i m_i * a_i }. -/
def InDualLattice (D : ToricQuotientData) (m : Fin D.n → Int) : Prop :=
  (D.p : Int) ∣ finSum (fun i : Fin D.n => m i * (D.a i : Int))

/-- Scaled j-th maximal cone sublattice p * L_j = span(p*e_i (i != j), a) inside p * N. -/
def InConeSublattice (D : ToricQuotientData) (j : Fin D.n) (u : Fin D.n → Int) : Prop :=
  ∃ (c : Int) (q : Fin D.n → Int),
    q j = 0 ∧ ∀ i : Fin D.n, u i = (D.p : Int) * q i + c * (D.a i : Int)

/-- Equivalence relation on p * N modulo the j-th maximal cone sublattice p * L_j. -/
def ConeQuotRel (D : ToricQuotientData) (j : Fin D.n)
    (u v : { w : Fin D.n → Int // InScaledLattice D w }) : Prop :=
  InConeSublattice D j (fun i => u.1 i - v.1 i)

/-- The finite quotient group N / L_j of the j-th maximal cone of the star subdivision. -/
def ConeQuotient (D : ToricQuotientData) (j : Fin D.n) : Type :=
  Quot (ConeQuotRel D j)

/-- A degree-k monomial in n + 1 variables x_0, ..., x_{n-1}, y. -/
abbrev Monom (n k : Nat) : Type :=
  { e : Fin (n + 1) → Nat // finNatSum e = k }

/-- Free Z-module of degree-k homogeneous polynomials in n + 1 variables. -/
abbrev HomPoly (n k : Nat) : Type :=
  List (Int × Monom n k)

/-- Decidable equality of exponent vectors in Fin (n + 1) → Nat. -/
def monomEq {n : Nat} (e1 e2 : Fin (n + 1) → Nat) : Bool :=
  (List.finRange (n + 1)).all (fun i => decide (e1 i = e2 i))

/-- Coefficient of a monomial e in a homogeneous polynomial P. -/
def polyCoeff {n k : Nat} : HomPoly n k → Monom n k → Int
  | [], _ => 0
  | (c, e') :: rest, e => (if monomEq e'.1 e.1 then c else 0) + polyCoeff rest e

/-- Identical vanishing of a homogeneous polynomial in Z[x_0, ..., x_{n-1}, y]_k. -/
def IsZeroPoly {n k : Nat} (P : HomPoly n k) : Prop :=
  ∀ e : Monom n k, polyCoeff P e = 0

/-- Addition of homogeneous polynomials of the same degree. -/
def polyAdd {n k : Nat} (P Q : HomPoly n k) : HomPoly n k :=
  P ++ Q

/-- Negation of a homogeneous polynomial. -/
def polyNeg {n k : Nat} (P : HomPoly n k) : HomPoly n k :=
  P.map (fun t => (-t.1, t.2))

/-- Integer scalar multiplication on homogeneous polynomials. -/
def polySmul {n k : Nat} (c : Int) (P : HomPoly n k) : HomPoly n k :=
  P.map (fun t => (c * t.1, t.2))

/-- Product of two monomials of degrees j and k. -/
def monomMul {n j k : Nat} (e1 : Monom n j) (e2 : Monom n k) : Monom n (j + k) :=
  ⟨fun i => e1.1 i + e2.1 i, by
    have hadd : ∀ {m : Nat} (f g : Fin m → Nat),
        finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f g
        simp only [finNatSum]
        rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
        omega
    rw [hadd, e1.2, e2.2]⟩

/-- Multiplication of homogeneous polynomials of degrees j and k. -/
def polyMul {n j k : Nat} (P : HomPoly n j) (Q : HomPoly n k) : HomPoly n (j + k) :=
  P.flatMap (fun t1 => Q.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2)))

/-- Degree-1 variable monomial x_i (for i < n) or y (for i = n). -/
def varMonom (n : Nat) (idx : Fin (n + 1)) : Monom n 1 :=
  ⟨fun i => if i = idx then 1 else 0, by
    have hbasis : ∀ {m : Nat} (r : Fin m),
        finNatSum (fun i : Fin m => if i = r then 1 else 0) = 1 := by
      intro m
      induction m with
      | zero => intro r; exact Fin.elim0 r
      | succ m ih =>
        intro r
        simp only [finNatSum]
        by_cases h : Fin.last m = r
        · subst h
          have hz : ∀ {t : Nat}, finNatSum (fun _ : Fin t => 0) = 0 := by
            intro t; induction t with
            | zero => rfl
            | succ t iht => simp only [finNatSum, iht]
          have hfun : (fun i : Fin m => if i.castSucc = Fin.last m then 1 else 0) = (fun _ => 0) := by
            funext i
            have hne : i.castSucc ≠ Fin.last m := Fin.ne_of_lt i.2
            simp [hne]
          rw [hfun, hz]; simp
        · have hlt : r.1 < m := by
            have h1 := r.2
            have h2 : r.1 ≠ m := fun heq => h (Fin.ext heq.symm)
            omega
          let r' : Fin m := ⟨r.1, hlt⟩
          have heq : (fun i : Fin m => if i.castSucc = r then 1 else 0) =
              (fun i : Fin m => if i = r' then 1 else 0) := by
            funext i
            have hiff : i.castSucc = r ↔ i = r' := by
              constructor
              · intro h1; exact Fin.ext (by simpa [r'] using congrArg Fin.val h1)
              · intro h1; exact Fin.ext (by simpa [r'] using congrArg Fin.val h1)
            simp [hiff]
          rw [heq, ih r']; simp [h]
    exact hbasis idx⟩

/-- The Stanley-Reisner generator monomial x_0 * x_1 * ... * x_{n-1} of degree n. -/
def srMonom (n : Nat) : Monom n n :=
  ⟨fun i => if i.1 < n then 1 else 0, by
    simp only [finNatSum, Fin.val_last, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
    have h1 : ∀ {m : Nat}, finNatSum (fun _ : Fin m => 1) = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [finNatSum, ih]
    have hfun : (fun i : Fin n => if i.castSucc.1 < n then 1 else 0) = (fun _ => 1) := by
      funext i; simp [i.2]
    rw [hfun, h1]⟩

/-- Linear relation generator sum_i m_i x_i + ((sum_i m_i a_i) / p) y for m in M. -/
def linGen (D : ToricQuotientData) (m : Fin D.n → Int) : HomPoly D.n 1 :=
  let yCoeff : Int := finSum (fun i : Fin D.n => m i * (D.a i : Int)) / (D.p : Int)
  (List.finRange D.n).map (fun i => (m i, varMonom D.n i.castSucc)) ++
    [(yCoeff, varMonom D.n (Fin.last D.n))]

/-- The linear relations ideal J_lin in degree k. -/
inductive InLinearIdeal (D : ToricQuotientData) : (k : Nat) → HomPoly D.n k → Prop
  | zero_poly {k : Nat} {P : HomPoly D.n k} : IsZeroPoly P → InLinearIdeal D k P
  | congr {k : Nat} {P Q : HomPoly D.n k} :
      IsZeroPoly (polyAdd P (polyNeg Q)) → InLinearIdeal D k Q → InLinearIdeal D k P
  | add {k : Nat} {P Q : HomPoly D.n k} :
      InLinearIdeal D k P → InLinearIdeal D k Q → InLinearIdeal D k (polyAdd P Q)
  | smul {k : Nat} (c : Int) {P : HomPoly D.n k} :
      InLinearIdeal D k P → InLinearIdeal D k (polySmul c P)
  | gen {k' : Nat} (m : Fin D.n → Int) (hm : InDualLattice D m) (Q : HomPoly D.n k') :
      InLinearIdeal D (k' + 1) (polyMul Q (linGen D m))

/-- The Danilov-Jurkiewicz ideal I_SR + J_lin in degree k. -/
inductive InDanilovIdeal (D : ToricQuotientData) : (k : Nat) → HomPoly D.n k → Prop
  | of_lin {k : Nat} {P : HomPoly D.n k} : InLinearIdeal D k P → InDanilovIdeal D k P
  | congr {k : Nat} {P Q : HomPoly D.n k} :
      IsZeroPoly (polyAdd P (polyNeg Q)) → InDanilovIdeal D k Q → InDanilovIdeal D k P
  | add {k : Nat} {P Q : HomPoly D.n k} :
      InDanilovIdeal D k P → InDanilovIdeal D k Q → InDanilovIdeal D k (polyAdd P Q)
  | smul {k : Nat} (c : Int) {P : HomPoly D.n k} :
      InDanilovIdeal D k P → InDanilovIdeal D k (polySmul c P)
  | sr_gen {k' : Nat} (Q : HomPoly D.n k') :
      InDanilovIdeal D (k' + D.n) (polyMul Q [(1, srMonom D.n)])

/-- Equivalence relation defining the degree-k Danilov-Jurkiewicz group A^k(Sigma_v). -/
def DanilovRel (D : ToricQuotientData) (k : Nat) (P Q : HomPoly D.n k) : Prop :=
  InDanilovIdeal D k (polyAdd P (polyNeg Q))

/-- The degree-k Danilov-Jurkiewicz Stanley-Reisner cohomology group A^k(Sigma_v). -/
def DanilovGroup (D : ToricQuotientData) (k : Nat) : Type :=
  Quot (DanilovRel D k)

/-- Integer power of an integer by a natural exponent. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | m + 1 => x * intPow x m

/-- Finite product of integers indexed by Fin m. -/
def finIntProd : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 1
  | _ + 1, f => finIntProd (fun i => f i.castSucc) * f (Fin.last _)

/-- Canonical evaluation of a monomial under Phi(x_i) = a_i * t, Phi(y) = -p * t. -/
def monomEval (D : ToricQuotientData) {k : Nat} (e : Monom D.n k) : Int :=
  finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (e.1 i.castSucc)) *
    intPow (-(D.p : Int)) (e.1 (Fin.last D.n))

/-- Canonical evaluation of a homogeneous polynomial under Phi(x_i) = a_i * t, Phi(y) = -p * t. -/
def srEval (D : ToricQuotientData) {k : Nat} : HomPoly D.n k → Int
  | [] => 0
  | (c, e) :: rest => c * monomEval D e + srEval D rest

/-- Explicit singular orbifold witness: n = 3, p = 3, a = (1, 1, 2). -/
def witnessData3 : ToricQuotientData where
  n := 3
  hn := by omega
  p := 3
  hp := ⟨by omega, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨q, hq⟩
    match d with
    | 0 => omega
    | 1 => left; rfl
    | 2 => omega
    | 3 => right; rfl
    | _ + 4 => omega⟩
  a := fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  ha_pos := by decide
  ha_ndvd := by decide

/-- All strictly increasing k-element subsets of Fin n. -/
def subsetsOfSize : (n k : Nat) → List (List (Fin n))
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => [[]]
  | n + 1, k + 1 =>
      (subsetsOfSize n (k + 1)).map (List.map Fin.castSucc) ++
      (subsetsOfSize n k).map (fun s => Fin.last n :: s.map Fin.castSucc)

/-- Product of weights over a subset of indices. -/
def subsetWeightProd {n : Nat} (a : Fin n → Nat) (s : List (Fin n)) : Nat :=
  s.foldl (fun acc i => acc * a i) 1

/-- Kawasaki's integer structure constant l_k(a) = lcm_{|S|=k} prod_{i in S} a_i. -/
def kawasakiL (n : Nat) (a : Fin n → Nat) (k : Nat) : Nat :=
  (subsetsOfSize n k).foldl (fun acc s => Nat.lcm acc (subsetWeightProd a s)) 1

/-- Kawasaki cup product on H^{2*}(P(a_0, ..., a_{n-1}), Z) = Fin n → Int. -/
def kawasakiMul (n : Nat) (a : Fin n → Nat) (f g : Fin n → Int) : Fin n → Int :=
  fun m =>
    finSum (fun j : Fin n =>
      if h : j.1 ≤ m.1 then
        ((kawasakiL n a j.1 * kawasakiL n a (m.1 - j.1) / kawasakiL n a m.1 : Nat) : Int) *
          f j * g ⟨m.1 - j.1, by omega⟩
      else 0)

/-- Unit element 1 in H^0 of Kawasaki's cohomology ring. -/
def kawasakiOne (n : Nat) : Fin n → Int :=
  fun k => if k.1 = 0 then 1 else 0

/-- Truncated polynomial multiplication in Z[t] / (t^n). -/
def truncPolyMul {n : Nat} (f g : Fin n → Int) : Fin n → Int :=
  fun m =>
    finSum (fun j : Fin n =>
      if h : j.1 ≤ m.1 then f j * g ⟨m.1 - j.1, by omega⟩ else 0)

/-- Canonical ring embedding H^{2*}(P(a), Z) -> Z[t]/(t^n) sending gamma_k to l_k(a) * t^k. -/
def kawasakiToPoly (n : Nat) (a : Fin n → Nat) (f : Fin n → Int) : Fin n → Int :=
  fun k => (kawasakiL n a k.1 : Int) * f k

/--
Main theorem for MathOverflow 314170 (Cohomology of toric blowup of C^n / G):
1. Cone multiplicities & smoothness: For every prime-order toric quotient C^n / G
   with isolated fixed point 0 and star subdivision Sigma_v, each maximal cone
   quotient N / L_j is canonically equivalent to Fin (a_j) (index a_j), and Sigma_v
   is smooth iff all weights a_j = 1.
2. Exact Danilov-Jurkiewicz Stanley-Reisner cohomology A^k(Sigma_v):
   - For all 0 <= k <= n - 1: A^k(Sigma_v) is canonically equivalent to Int via srEval,
     and is strictly torsion-free (m * P in I_SR + J_lin with m > 0 implies P in I_SR + J_lin).
   - For all k >= n: A^k(Sigma_v) is canonically equivalent to Fin (prod a_i) via
     srEval mod (prod a_i), and for witness (n, p, a) = (3, 3, (1, 1, 2)) exhibits an
     explicit non-zero 2-torsion element at k = 3.
3. Kawasaki integral cohomology ring H^{2*}(P(a), Z):
   - l_k(a) > 0 and l_{j+k}(a) | l_j(a) * l_k(a) for all j + k < n.
   - kawasakiMul makes Fin n -> Int (torsion-free in every degree k <= n - 1) into a
     commutative, associative, unital graded ring embedding injectively into Z[t]/(t^n)
     via kawasakiToPoly.
   - All l_k(a) = 1 (k < n) iff all a_i = 1; for P(1, 1, 2), l_0 = 1, l_1 = 2, l_2 = 2
     and gamma_1^2 = 2 * gamma_2.
-/
theorem main :
    (∀ (D : ToricQuotientData),
      (∀ (j : Fin D.n),
        ∃ e : ConeQuotient D j ≃ Fin (D.a j),
          ∀ (u : { w : Fin D.n → Int // InScaledLattice D w }) (c : Int),
            (∀ i : Fin D.n, (D.p : Int) ∣ (u.1 i - c * (D.a i : Int))) →
            ((e (Quot.mk (ConeQuotRel D j) u)).1 : Int) =
              ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int)) ∧
      ((∀ (j : Fin D.n) (u : Fin D.n → Int), InScaledLattice D u → InConeSublattice D j u) ↔
        (∀ j : Fin D.n, D.a j = 1))) ∧
    (∀ (D : ToricQuotientData),
      (∀ (k : Nat), k < D.n →
        (∃ e : DanilovGroup D k ≃ Int,
          ∀ P : HomPoly D.n k, e (Quot.mk (DanilovRel D k) P) = srEval D P) ∧
        (∀ (m : Nat), 0 < m → ∀ (P : HomPoly D.n k),
          InDanilovIdeal D k (polySmul (m : Int) P) → InDanilovIdeal D k P)) ∧
      (∀ (k : Nat), D.n ≤ k →
        ∃ e : DanilovGroup D k ≃ Fin (prodWeights D),
          ∀ P : HomPoly D.n k,
            ((e (Quot.mk (DanilovRel D k) P)).1 : Int) =
              srEval D P % (prodWeights D : Int))) ∧
    (∃ P : HomPoly witnessData3.n witnessData3.n,
      ¬ InDanilovIdeal witnessData3 witnessData3.n P ∧
      InDanilovIdeal witnessData3 witnessData3.n (polySmul 2 P)) ∧
    (∀ (D : ToricQuotientData),
      (∀ k : Nat, k < D.n → 0 < kawasakiL D.n D.a k) ∧
      (∀ j k : Nat, j + k < D.n →
        kawasakiL D.n D.a (j + k) ∣ kawasakiL D.n D.a j * kawasakiL D.n D.a k) ∧
      (∀ f g : Fin D.n → Int, kawasakiMul D.n D.a f g = kawasakiMul D.n D.a g f) ∧
      (∀ f g h : Fin D.n → Int,
        kawasakiMul D.n D.a (kawasakiMul D.n D.a f g) h =
          kawasakiMul D.n D.a f (kawasakiMul D.n D.a g h)) ∧
      (∀ f : Fin D.n → Int, kawasakiMul D.n D.a (kawasakiOne D.n) f = f) ∧
      (∀ f g : Fin D.n → Int,
        kawasakiToPoly D.n D.a f = kawasakiToPoly D.n D.a g → f = g) ∧
      (∀ f g : Fin D.n → Int,
        kawasakiToPoly D.n D.a (kawasakiMul D.n D.a f g) =
          truncPolyMul (kawasakiToPoly D.n D.a f) (kawasakiToPoly D.n D.a g)) ∧
      ((∀ k : Nat, k < D.n → kawasakiL D.n D.a k = 1) ↔ (∀ i : Fin D.n, D.a i = 1))) ∧
    (kawasakiL witnessData3.n witnessData3.a 0 = 1 ∧
      kawasakiL witnessData3.n witnessData3.a 1 = 2 ∧
      kawasakiL witnessData3.n witnessData3.a 2 = 2 ∧
      kawasakiMul witnessData3.n witnessData3.a
        (fun k => if k.1 = 1 then 1 else 0) (fun k => if k.1 = 1 then 1 else 0) ⟨2, Nat.lt_succ_self 2⟩ = 2) := by
  sorry

end OMA.S_mo_314170
