import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_155947

-- Finite sums and products in a commutative ring
def finSum {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, g => finSum n g + g n

def finProd {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 1
  | n + 1, g => finProd n g * g n

def listSumR {R : Type} [CommRing R] : List R → R
  | [] => 0
  | a :: l => a + listSumR l

-- Strict formal power series f(t) = sum_{k >= 0} f(k) t^{k+1} with f(0) = 1
def powCoeff {R : Type} [CommRing R] (f : Nat → R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m => finSum (m + 1) (fun j => powCoeff f n j * f (m - j))

def strictId (R : Type) [CommRing R] : Nat → R :=
  fun n => if n = 0 then 1 else 0

def strictComp {R : Type} [CommRing R] (f g : Nat → R) : Nat → R :=
  fun m => finSum (m + 1) (fun j => f j * powCoeff g (j + 1) (m - j))

-- Monomials in Z[x_0, x_1, ...] as exponent lists with trailing zeros trimmed
def trim : List Nat → List Nat
  | [] => []
  | a :: l =>
      match trim l with
      | [] => if a = 0 then [] else [a]
      | l' => a :: l'

def monExp (m : List Nat) (i : Nat) : Nat :=
  m.getD i 0

def listSum : List Nat → Nat
  | [] => 0
  | a :: l => a + listSum l

def omegaWeightAux : Nat → List Nat → Nat
  | _, [] => 0
  | k, a :: l => k * a + omegaWeightAux (k + 1) l

def omegaWeight (ω : List Nat) : Nat :=
  omegaWeightAux 1 ω

def monMulRaw : List Nat → List Nat → List Nat
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: monMulRaw l₁ l₂

def monMul (m₁ m₂ : List Nat) : List Nat :=
  trim (monMulRaw m₁ m₂)

def monPowVar (i e : Nat) : List Nat :=
  if e = 0 then [] else List.replicate i 0 ++ [e]

def monVar (i : Nat) : List Nat :=
  monPowVar i 1

def monDec : List Nat → Nat → List Nat
  | [], _ => []
  | a :: l, 0 => trim ((a - 1) :: l)
  | a :: l, i + 1 => trim (a :: monDec l i)

-- Polynomials in Z[x_0, x_1, ...] as finite Z-linear combinations of monomials
abbrev RawPoly := List (List Nat × Int)

def rawCoeff : RawPoly → List Nat → Int
  | [], _ => 0
  | (α, c) :: rest, m => (if trim α = trim m then c else 0) + rawCoeff rest m

def PolyEq (P Q : RawPoly) : Prop :=
  ∀ m : List Nat, rawCoeff P m = rawCoeff Q m

def polyZero : RawPoly := []

def polyVar (i : Nat) : RawPoly := [(monVar i, 1)]

def polyAdd (P Q : RawPoly) : RawPoly := P ++ Q

def polyNeg (P : RawPoly) : RawPoly :=
  P.map (fun p => (p.1, -p.2))

def polySmul (c : Int) (P : RawPoly) : RawPoly :=
  P.map (fun p => (p.1, c * p.2))

def polyMul (P Q : RawPoly) : RawPoly :=
  P.flatMap (fun p => Q.map (fun q => (monMul p.1 q.1, p.2 * q.2)))

def polyMaxVar : RawPoly → Nat
  | [] => 0
  | (α, _) :: rest => max α.length (polyMaxVar rest)

def polyPartial (i : Nat) (P : RawPoly) : RawPoly :=
  P.map (fun p => (monDec p.1 i, p.2 * (monExp p.1 i : Int)))

-- First-order Witt differential operator D_k = sum_i x_i^{k+1} d/dx_i
def wittDiff (k : Nat) (P : RawPoly) : RawPoly :=
  (List.range (polyMaxVar P)).foldr
    (fun i acc => polyAdd (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i P)) acc)
    polyZero

-- Diagonal pullback action of f in Aut(A^1_hat)(R) on Z[x_0, x_1, ...]
def monPullbackCoeff {R : Type} [CommRing R] (f : Nat → R) (α β : List Nat) : R :=
  finProd (max α.length β.length) (fun i =>
    if monExp α i ≤ monExp β i then powCoeff f (monExp α i) (monExp β i - monExp α i) else 0)

def polyPullbackCoeff {R : Type} [CommRing R] (f : Nat → R) : RawPoly → List Nat → R
  | [], _ => 0
  | (α, c) :: rest, β => (c : R) * monPullbackCoeff f α β + polyPullbackCoeff f rest β

-- Coordinate monomials b^omega(f) = prod_j f(j+1)^{omega_j} in O(Aut(A^1_hat))(R)
def evalMon {R : Type} [CommRing R] (f : Nat → R) (ω : List Nat) : R :=
  finProd ω.length (fun j => (f (j + 1)) ^ (monExp ω j))

-- Enumeration of all exponent vectors omega of weight sum_j (j+1)*omega_j <= rem
def boundedSeqs : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, rem =>
      (List.range (rem / (k + 1) + 1)).flatMap (fun c =>
        (boundedSeqs k (rem - c * (k + 1))).map (fun l => l ++ [c]))

-- All ordered decompositions omega_1 + omega_2 = omega
def splitPairs : List Nat → List (List Nat × List Nat)
  | [] => [([], [])]
  | a :: l =>
      (List.range (a + 1)).flatMap (fun c =>
        (splitPairs l).map (fun p => (c :: p.1, (a - c) :: p.2)))

-- Main theorem: algebro-geometric origin of the Landweber-Novikov algebra action
-- on Z[x_0, x_1, ...] via the diagonal pullback of Aut(A^1_hat), its uniqueness,
-- Cartan formula, differential operator realization, Witt bracket, and faithfulness.
theorem main :
    -- Part 1: Aut(A^1_hat)(R) is a group under strict formal power series composition
    (∀ (R : Type) [CommRing R],
      strictId R 0 = 1 ∧
      (∀ f g : Nat → R, f 0 = 1 → g 0 = 1 → strictComp f g 0 = 1) ∧
      (∀ f : Nat → R, f 0 = 1 → strictComp (strictId R) f = f ∧ strictComp f (strictId R) = f) ∧
      (∀ f g h : Nat → R, f 0 = 1 → g 0 = 1 → h 0 = 1 →
        strictComp (strictComp f g) h = strictComp f (strictComp g h)) ∧
      (∀ f : Nat → R, f 0 = 1 →
        ∃ g : Nat → R, g 0 = 1 ∧ strictComp f g = strictId R ∧ strictComp g f = strictId R)) ∧
    -- Part 2: Diagonal pullback action of Aut(A^1_hat)(R) on Z[x_0, x_1, ...]
    (∀ (R : Type) [CommRing R] (f g : Nat → R), f 0 = 1 → g 0 = 1 →
      (∀ P β, polyPullbackCoeff (strictId R) P β = (rawCoeff P β : R)) ∧
      (∀ i k, polyPullbackCoeff f (polyVar i) (monPowVar i (k + 1)) = f k) ∧
      (∀ a d, powCoeff (strictComp f g) a d =
        finSum (d + 1) (fun c => powCoeff f a c * powCoeff g (a + c) (d - c))) ∧
      (∀ α₁ α₂ β, monPullbackCoeff f (monMul α₁ α₂) β =
        listSumR ((splitPairs β).map (fun p =>
          monPullbackCoeff f α₁ p.1 * monPullbackCoeff f α₂ p.2)))) ∧
    -- Part 3: Unique Landweber-Novikov coaction operations s_omega, Cartan formula,
    -- differential operator realization, quadratic/Witt relations, and faithfulness
    (∃ sOp : List Nat → RawPoly → RawPoly,
      -- Respects polynomial equivalence and trimmed index equivalence
      (∀ ω₁ ω₂ P Q, trim ω₁ = trim ω₂ → PolyEq P Q → PolyEq (sOp ω₁ P) (sOp ω₂ Q)) ∧
      -- Z-linearity
      (∀ ω P Q, PolyEq (sOp ω (polyAdd P Q)) (polyAdd (sOp ω P) (sOp ω Q))) ∧
      (∀ ω c P, PolyEq (sOp ω (polySmul c P)) (polySmul c (sOp ω P))) ∧
      -- Exact algebro-geometric dual pairing bridge
      (∀ (R : Type) [CommRing R] (f : Nat → R), f 0 = 1 →
        ∀ P β, polyPullbackCoeff f P β =
          listSumR ((boundedSeqs (listSum β) (listSum β)).map (fun ω =>
            (rawCoeff (sOp ω P) β : R) * evalMon f ω))) ∧
      -- Uniqueness of sOp from the universal algebro-geometric pullback
      (∀ sOp' : List Nat → RawPoly → RawPoly,
        (∀ ω₁ ω₂ P, trim ω₁ = trim ω₂ → PolyEq (sOp' ω₁ P) (sOp' ω₂ P)) →
        (∀ ω P β, listSum β < omegaWeight ω → rawCoeff (sOp' ω P) β = 0) →
        (∀ (R : Type) [CommRing R] (f : Nat → R), f 0 = 1 →
          ∀ P β, polyPullbackCoeff f P β =
            listSumR ((boundedSeqs (listSum β) (listSum β)).map (fun ω =>
              (rawCoeff (sOp' ω P) β : R) * evalMon f ω))) →
        ∀ ω P, PolyEq (sOp' ω P) (sOp ω P)) ∧
      -- Identity and Cartan / Leibniz formula
      (∀ P, PolyEq (sOp [] P) P) ∧
      (∀ ω P Q, PolyEq (sOp ω (polyMul P Q))
        ((splitPairs ω).foldr
          (fun p acc => polyAdd (polyMul (sOp p.1 P) (sOp p.2 Q)) acc) polyZero)) ∧
      -- First-order differential operator identification s_{e_k} = sum_i x_i^{k+1} d/dx_i
      (∀ k P, 1 ≤ k → PolyEq (sOp (monVar (k - 1)) P) (wittDiff k P)) ∧
      -- Action on single variables x_i
      (∀ i k, 1 ≤ k → PolyEq (sOp (monVar (k - 1)) (polyVar i)) [(monPowVar i (k + 1), 1)]) ∧
      (∀ i ω, 2 ≤ listSum ω → PolyEq (sOp ω (polyVar i)) polyZero) ∧
      -- Quadratic Landweber-Novikov composition and Witt Lie bracket
      (∀ j P, 1 ≤ j →
        PolyEq (sOp (monVar (j - 1)) (sOp (monVar (j - 1)) P))
          (polyAdd (polySmul 2 (sOp (monPowVar (j - 1) 2) P))
            (polySmul (j + 1 : Int) (sOp (monVar (2 * j - 1)) P)))) ∧
      (∀ j k P, 1 ≤ j → 1 ≤ k → j ≠ k →
        PolyEq (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) P))
          (polyAdd (sOp (monMul (monVar (j - 1)) (monVar (k - 1))) P)
            (polySmul (k + 1 : Int) (sOp (monVar (j + k - 1)) P)))) ∧
      (∀ j k P, 1 ≤ j → 1 ≤ k →
        PolyEq
          (polyAdd (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) P))
            (polyNeg (sOp (monVar (k - 1)) (sOp (monVar (j - 1)) P))))
          (polySmul ((k : Int) - (j : Int)) (sOp (monVar (j + k - 1)) P))) ∧
      -- Non-degeneracy witness: [s_{e_1}, s_{e_2}](x_0) = x_0^4 != 0
      (rawCoeff
        (polyAdd (sOp (monVar 0) (sOp (monVar 1) (polyVar 0)))
          (polyNeg (sOp (monVar 1) (sOp (monVar 0) (polyVar 0)))))
        (monPowVar 0 4) = 1) ∧
      -- Faithfulness: {s_omega} is Z-linearly independent in End_Z(Z[x_0, x_1, ...])
      (∀ L : List (List Nat × Int),
        (L.map (fun p => trim p.1)).Nodup →
        (∀ P, PolyEq
          (L.foldr (fun p acc => polyAdd (polySmul p.2 (sOp p.1 P)) acc) polyZero) polyZero) →
        ∀ p ∈ L, p.2 = 0)) := by
  sorry

end OMA.S_mo_155947
