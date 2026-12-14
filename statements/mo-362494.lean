import Mathlib.Init

/-!
# Lie Algebra Cohomology Over a Discrete Valuation Ring (`mo-362494`)

For any prime `p`, we work concretely over the discrete valuation ring `ℤ_{(p)} ⊂ ℚ`
(reduced rationals with denominator coprime to `p`), with fraction field `ℚ` and residue
field `𝔽_p = ℤ/pℤ`.

Given any finite-rank free Lie algebra family `𝔤` on `ℤ_{(p)}^n` specified by structure
constants `c : Nat → Nat → Nat → RatQ` satisfying `ℤ_{(p)}`-integrality, skew-symmetry,
and the Jacobi identity, we construct the concrete Chevalley–Eilenberg cochain complex
`C^q(𝔤, -) = ⋀^q ((-)ⁿ)*` via its exact coboundary matrices `ceMatrix c q` in the
standard wedge basis of strictly increasing `q`-tuples, and prove:

1. **Cochain Complex Identity**: `d^{q+1} ∘ d^q = 0` over `ℤ_{(p)}` (and hence over `ℚ`
   and `𝔽_p`) for all degrees `q`.
2. **Smith Normal Form over the DVR `ℤ_{(p)}`**: Every matrix `M` over `ℤ_{(p)}` admits
   invertible `ℤ_{(p)}`-matrices `U, V` putting `U M V` into diagonal form
   `diag(p^{e_0}, ..., p^{e_{ρ-1}}, 0, ..., 0)` with `0 ≤ e_0 ≤ ... ≤ e_{ρ-1}`.
3. **Universal Coefficient Theorem, Upper Semicontinuity & Euler Characteristic**:
   For every degree `q`, the special-fiber and generic-fiber Chevalley–Eilenberg Betti
   numbers `b_spec(q) = dim_{𝔽_p} H^q(𝔤_{𝔽_p}, 𝔽_p)` and
   `b_gen(q) = dim_ℚ H^q(𝔤_ℚ, ℚ)` exist uniquely and satisfy:
   - Exact torsion-jump formula: `b_spec(q) = b_gen(q) + τ_{q-1} + τ_q`, where `τ_k` is
     the number of positive-valuation invariant factors of `d^k` (the `p`-torsion rank of
     `H^{k+1}(𝔤, ℤ_{(p)})`);
   - Upper semicontinuity: `b_spec(q) ≥ b_gen(q)`;
   - Exact no-jump criterion: `(∀ q, b_spec(q) = b_gen(q)) ↔ (∀ q, τ_q = 0)`;
   - Euler characteristic invariance:
     `∑_{q=0}^n (-1)^q b_spec(q) = ∑_{q=0}^n (-1)^q b_gen(q) = (if n = 0 then 1 else 0)`.
4. **Concrete Reductive-to-Nilpotent DVR Family Witness (`sl₂(ℚ) ⇝ 𝔥₃(𝔽_p)`)**:
   For every odd prime `p`, the 3-dimensional Lie algebra family `𝔤_p` over `ℤ_{(p)}`
   with `[e₂, e₀] = 2p e₀`, `[e₂, e₁] = -2p e₁`, `[e₀, e₁] = e₂` has:
   - Generic fiber over `ℚ` simple/reductive (nondegenerate Killing form with
     `det(κ) = -128 p⁴ ≠ 0`, and explicit Lie algebra isomorphism to `sl₂(ℚ)`), with
     Betti numbers `(1, 0, 0, 1)`;
   - Special fiber over `𝔽_p` 2-step nilpotent and non-abelian (the 3-dimensional
     Heisenberg algebra `𝔥₃(𝔽_p)`), with Betti numbers `(1, 2, 2, 1)`;
   - Strict cohomology jump `τ₀ = 0, τ₁ = 2, τ₂ = 0` matching the UCT formula.
-/

namespace OMA.S_mo_362494

section ConcreteDVR

/-- Concrete rational number `num / (denPred + 1)` (unreduced pair; equality is `ratEq`). -/
structure RatQ where
  num : Int
  denPred : Nat
  deriving DecidableEq

/-- Actual positive denominator `denPred + 1` as a `Nat`. -/
def RatQ.den (x : RatQ) : Nat := x.denPred + 1

/-- Construct a reduced rational number from numerator `a` and positive denominator `b`. -/
def RatQ.mkReduced (a : Int) (b : Nat) : RatQ :=
  if b == 0 then ⟨0, 0⟩
  else
    let g := Nat.gcd a.natAbs b
    let g' := if g == 0 then 1 else g
    ⟨a / (g' : Int), b / g' - 1⟩

/-- Integer embedding `ℤ → ℚ`. -/
def RatQ.ofInt (n : Int) : RatQ := ⟨n, 0⟩

/-- Rational equality `a / b = c / d` via cross-multiplication. -/
def ratEq (x y : RatQ) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

/-- Rational addition. -/
def RatQ.add (x y : RatQ) : RatQ :=
  RatQ.mkReduced (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den)

/-- Rational negation. -/
def RatQ.neg (x : RatQ) : RatQ :=
  ⟨-x.num, x.denPred⟩

/-- Rational subtraction. -/
def RatQ.sub (x y : RatQ) : RatQ :=
  RatQ.add x (RatQ.neg y)

/-- Rational multiplication. -/
def RatQ.mul (x y : RatQ) : RatQ :=
  RatQ.mkReduced (x.num * y.num) (x.den * y.den)

instance : Zero RatQ := ⟨RatQ.ofInt 0⟩
instance : One RatQ := ⟨RatQ.ofInt 1⟩
instance : Add RatQ := ⟨RatQ.add⟩
instance : Neg RatQ := ⟨RatQ.neg⟩
instance : Sub RatQ := ⟨RatQ.sub⟩
instance : Mul RatQ := ⟨RatQ.mul⟩

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Membership in the concrete discrete valuation ring `ℤ_{(p)} ⊂ ℚ`:
the reduced denominator of `x` is not divisible by `p`. -/
def IsLocInt (p : Nat) (x : RatQ) : Prop :=
  ¬ (p ∣ x.den / Nat.gcd x.num.natAbs x.den)

/-- Modular exponentiation `a^e mod p`. -/
def powMod (p a : Nat) : Nat → Nat
  | 0 => 1 % p
  | e + 1 => (a * powMod p a e) % p

/-- Residue field reduction `ℤ_{(p)} → 𝔽_p = {0, ..., p - 1}` (using `b^(p-2) mod p`). -/
def redMod (p : Nat) (x : RatQ) : Nat :=
  let g := Nat.gcd x.num.natAbs x.den
  let g' := if g == 0 then 1 else g
  let a := x.num / (g' : Int)
  let b := x.den / g'
  let aMod := (a.emod (p : Int)).toNat
  (aMod * powMod p (b % p) (p - 2)) % p

/-- Sum of `f 0, ..., f (n - 1)` in `RatQ`. -/
def sumRatQ : Nat → (Nat → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => sumRatQ n f + f n

/-- Sum of `f 0, ..., f (n - 1)` in `Nat` modulo `p`. -/
def sumMod (p : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => (sumMod p n f + f n) % p

/-- Alternating integer sum `∑_{i=0}^{n-1} (-1)^i f(i)`. -/
def altSumInt : Nat → (Nat → Nat) → Int
  | 0, _ => 0
  | n + 1, f => altSumInt n f + (if n % 2 == 0 then (f n : Int) else -(f n : Int))

end ConcreteDVR

section MatricesAndRank

/-- An `m × r` matrix over `RatQ` is represented as `Nat → Nat → RatQ`. -/
abbrev MatQ := Nat → Nat → RatQ

/-- An `m × r` matrix over `𝔽_p` is represented as `Nat → Nat → Nat`. -/
abbrev MatFp := Nat → Nat → Nat

/-- Matrix equality on `m × r` entries over `ℚ`. -/
def MatEqQ (m r : Nat) (A B : MatQ) : Prop :=
  ∀ i j : Nat, i < m → j < r → ratEq (A i j) (B i j)

/-- Matrix equality on `m × r` entries over `𝔽_p`. -/
def MatEqFp (p m r : Nat) (A B : MatFp) : Prop :=
  ∀ i j : Nat, i < m → j < r → A i j % p = B i j % p

/-- Matrix multiplication `(A * B)` of `m × k` and `k × r` matrices over `ℚ`. -/
def matMulQ (k : Nat) (A B : MatQ) : MatQ :=
  fun i j => sumRatQ k (fun t => A i t * B t j)

/-- Matrix multiplication `(A * B)` of `m × k` and `k × r` matrices over `𝔽_p`. -/
def matMulFp (p k : Nat) (A B : MatFp) : MatFp :=
  fun i j => sumMod p k (fun t => (A i t * B t j) % p)

/-- Identity matrix over `ℚ`. -/
def matIdQ : MatQ :=
  fun i j => if i == j then 1 else 0

/-- Identity matrix over `𝔽_p`. -/
def matIdFp (p : Nat) : MatFp :=
  fun i j => if i == j then 1 % p else 0

/-- Zero matrix over `ℚ`. -/
def matZeroQ : MatQ :=
  fun _ _ => 0

/-- Rank-`ρ` standard diagonal block `diag(1, ..., 1, 0, ..., 0)` over `ℚ`. -/
def diagIdQ (ρ : Nat) : MatQ :=
  fun i j => if i == j && i < ρ then 1 else 0

/-- Rank-`ρ` standard diagonal block `diag(1, ..., 1, 0, ..., 0)` over `𝔽_p`. -/
def diagIdFp (p ρ : Nat) : MatFp :=
  fun i j => if i == j && i < ρ then 1 % p else 0

/-- Diagonal matrix `diag(p^{e_0}, ..., p^{e_{ρ-1}}, 0, ..., 0)` over `ℤ_{(p)}`. -/
def diagPowQ (p ρ : Nat) (exps : Nat → Nat) : MatQ :=
  fun i j => if i == j && i < ρ then RatQ.ofInt ((p ^ exps i : Nat) : Int) else 0

/-- Entrywise `ℤ_{(p)}`-integrality of an `m × r` matrix. -/
def IsLocIntMat (p m r : Nat) (A : MatQ) : Prop :=
  ∀ i j : Nat, i < m → j < r → IsLocInt p (A i j)

/-- Entrywise reduction modulo `p` of a `ℤ_{(p)}`-matrix. -/
def redModMat (p : Nat) (A : MatQ) : MatFp :=
  fun i j => redMod p (A i j)

/-- Invertibility in `GL_m(ℚ)`. -/
def IsInvMatQ (m : Nat) (U : MatQ) : Prop :=
  ∃ Uinv : MatQ, MatEqQ m m (matMulQ m U Uinv) matIdQ ∧ MatEqQ m m (matMulQ m Uinv U) matIdQ

/-- Invertibility in `GL_m(ℤ_{(p)})`. -/
def IsInvMatLoc (p m : Nat) (U : MatQ) : Prop :=
  IsLocIntMat p m m U ∧
  ∃ Uinv : MatQ, IsLocIntMat p m m Uinv ∧
    MatEqQ m m (matMulQ m U Uinv) matIdQ ∧ MatEqQ m m (matMulQ m Uinv U) matIdQ

/-- Invertibility in `GL_m(𝔽_p)`. -/
def IsInvMatFp (p m : Nat) (U : MatFp) : Prop :=
  ∃ Uinv : MatFp,
    MatEqFp p m m (matMulFp p m U Uinv) (matIdFp p) ∧
    MatEqFp p m m (matMulFp p m Uinv U) (matIdFp p)

/-- An `m × r` matrix `M` over `ℚ` has rank `ρ`. -/
def MatRankQ (m r : Nat) (M : MatQ) (ρ : Nat) : Prop :=
  ρ ≤ m ∧ ρ ≤ r ∧
  ∃ U V : MatQ, IsInvMatQ m U ∧ IsInvMatQ r V ∧
    MatEqQ m r (matMulQ r (matMulQ m U M) V) (diagIdQ ρ)

/-- An `m × r` matrix `M` over `𝔽_p` has rank `ρ`. -/
def MatRankFp (p m r : Nat) (M : MatFp) (ρ : Nat) : Prop :=
  ρ ≤ m ∧ ρ ≤ r ∧
  ∃ U V : MatFp, IsInvMatFp p m U ∧ IsInvMatFp p r V ∧
    MatEqFp p m r (matMulFp p r (matMulFp p m U M) V) (diagIdFp p ρ)

/-- Smith Normal Form of an `m × r` matrix `M` over the DVR `ℤ_{(p)}` with rank `ρ`
and nondecreasing invariant-factor valuations `exps 0 ≤ ... ≤ exps (ρ - 1)`. -/
def HasSNF (p m r : Nat) (M : MatQ) (ρ : Nat) (exps : Nat → Nat) : Prop :=
  ρ ≤ m ∧ ρ ≤ r ∧
  (∀ i j : Nat, i ≤ j → j < ρ → exps i ≤ exps j) ∧
  ∃ U V : MatQ, IsInvMatLoc p m U ∧ IsInvMatLoc p r V ∧
    MatEqQ m r (matMulQ r (matMulQ m U M) V) (diagPowQ p ρ exps)

/-- Number of positive invariant-factor valuations `exps i ≥ 1` among `0 ≤ i < ρ`
(the `p`-torsion rank contributed by `M`). -/
def countPos : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, exps => countPos k exps + (if exps k ≥ 1 then 1 else 0)

end MatricesAndRank

section ChevalleyEilenberg

/-- Binomial coefficient `C(n, q)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, q + 1 => binom n (q + 1) + binom n q

/-- Strictly increasing `q`-tuples in `{0, ..., n - 1}` (standard basis of `⋀^q (R^n)*`). -/
def incTuples : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, q + 1 => incTuples n (q + 1) ++ (incTuples n q).map (fun l => l ++ [n])

/-- Remove elements at positions `a` and `b` from a list. -/
def eraseTwo (l : List Nat) (a b : Nat) : List Nat :=
  (l.zipIdx).filterMap (fun pair => if pair.2 == a || pair.2 == b then none else some pair.1)

/-- Sign (`1`, `-1`, or `0`) of inserting `m` into the strictly increasing list `rest`
to match the strictly increasing list `target`. -/
def insertSign (target rest : List Nat) (m : Nat) : Int :=
  if rest.contains m then 0
  else
    let left := rest.filter (fun x => x < m)
    let right := rest.filter (fun x => m < x)
    if left ++ (m :: right) == target then
      if left.length % 2 == 0 then 1 else -1
    else 0

/-- Sum of `f a b` over all pairs `0 ≤ a < b < len`. -/
def sumPairs (len : Nat) (f : Nat → Nat → RatQ) : RatQ :=
  sumRatQ len (fun b => sumRatQ b (fun a => f a b))

/-- Exact `(I, J)` entry of the Chevalley–Eilenberg coboundary `d^q : C^q → C^{q+1}`
for structure constants `c` on rank `n`. -/
def ceEntry (n : Nat) (c : Nat → Nat → Nat → RatQ) (I J : List Nat) : RatQ :=
  sumPairs I.length (fun a b =>
    let sgnAB : Int := if (a + b) % 2 == 0 then 1 else -1
    let ia := I.getD a 0
    let ib := I.getD b 0
    let rest := eraseTwo I a b
    sumRatQ n (fun m =>
      let sgnIns := insertSign J rest m
      RatQ.ofInt (sgnAB * sgnIns) * c ia ib m))

/-- Chevalley–Eilenberg coboundary matrix `d^q : C^q → C^{q+1}` of size
`binom n (q + 1) × binom n q`. -/
def ceMatrix (n : Nat) (c : Nat → Nat → Nat → RatQ) (q : Nat) : MatQ :=
  let rows := incTuples n (q + 1)
  let cols := incTuples n q
  fun rIdx cIdx => ceEntry n c (rows.getD rIdx []) (cols.getD cIdx [])

/-- A finite-rank free Lie algebra family on `ℤ_{(p)}^n` specified by structure constants `c`. -/
def IsLieAlgFamily (p n : Nat) (c : Nat → Nat → Nat → RatQ) : Prop :=
  (∀ i j k : Nat, i < n → j < n → k < n → IsLocInt p (c i j k)) ∧
  (∀ i k : Nat, i < n → k < n → ratEq (c i i k) 0) ∧
  (∀ i j k : Nat, i < n → j < n → k < n → ratEq (c i j k + c j i k) 0) ∧
  (∀ i j k r : Nat, i < n → j < n → k < n → r < n →
    ratEq (sumRatQ n (fun m =>
      c i j m * c m k r + c j k m * c m i r + c k i m * c m j r)) 0)

/-- Generic-fiber `q`-th Chevalley–Eilenberg Betti number `dim_ℚ H^q(𝔤_ℚ, ℚ) = b`. -/
def IsGenericBetti (n : Nat) (c : Nat → Nat → Nat → RatQ) (q b : Nat) : Prop :=
  ∃ ρPrev ρCurr : Nat,
    (if q = 0 then ρPrev = 0
      else MatRankQ (binom n q) (binom n (q - 1)) (ceMatrix n c (q - 1)) ρPrev) ∧
    MatRankQ (binom n (q + 1)) (binom n q) (ceMatrix n c q) ρCurr ∧
    b + ρPrev + ρCurr = binom n q

/-- Special-fiber `q`-th Chevalley–Eilenberg Betti number `dim_{𝔽_p} H^q(𝔤_{𝔽_p}, 𝔽_p) = b`. -/
def IsSpecialBetti (p n : Nat) (c : Nat → Nat → Nat → RatQ) (q b : Nat) : Prop :=
  ∃ ρPrev ρCurr : Nat,
    (if q = 0 then ρPrev = 0
      else MatRankFp p (binom n q) (binom n (q - 1)) (redModMat p (ceMatrix n c (q - 1))) ρPrev) ∧
    MatRankFp p (binom n (q + 1)) (binom n q) (redModMat p (ceMatrix n c q)) ρCurr ∧
    b + ρPrev + ρCurr = binom n q

/-- `p`-torsion rank `τ_q` of `H^{q+1}(𝔤, ℤ_{(p)})`, defined via the Smith Normal Form
of `d^q = ceMatrix n c q` over `ℤ_{(p)}`. -/
def IsTorsionJump (p n : Nat) (c : Nat → Nat → Nat → RatQ) (q τ : Nat) : Prop :=
  ∃ (ρ : Nat) (exps : Nat → Nat),
    HasSNF p (binom n (q + 1)) (binom n q) (ceMatrix n c q) ρ exps ∧
    τ = countPos ρ exps

end ChevalleyEilenberg

section ConcreteWitness

/-- The 3-dimensional contraction family `𝔤_p` over `ℤ_{(p)}` with basis `(e₀, e₁, e₂)`
and brackets `[e₂, e₀] = 2p e₀`, `[e₂, e₁] = -2p e₁`, `[e₀, e₁] = e₂`. -/
def sl2Contraction (p : Nat) (i j k : Nat) : RatQ :=
  if i == 0 && j == 1 && k == 2 then RatQ.ofInt 1
  else if i == 1 && j == 0 && k == 2 then RatQ.ofInt (-1)
  else if i == 2 && j == 0 && k == 0 then RatQ.ofInt (2 * (p : Int))
  else if i == 0 && j == 2 && k == 0 then RatQ.ofInt (-(2 * (p : Int)))
  else if i == 2 && j == 1 && k == 1 then RatQ.ofInt (-(2 * (p : Int)))
  else if i == 1 && j == 2 && k == 1 then RatQ.ofInt (2 * (p : Int))
  else 0

/-- Standard `sl₂` structure constants on `(e₀, e₁, e₂)` (`[e₂, e₀] = 2 e₀`,
`[e₂, e₁] = -2 e₁`, `[e₀, e₁] = e₂`). -/
def sl2Std (i j k : Nat) : RatQ :=
  if i == 0 && j == 1 && k == 2 then RatQ.ofInt 1
  else if i == 1 && j == 0 && k == 2 then RatQ.ofInt (-1)
  else if i == 2 && j == 0 && k == 0 then RatQ.ofInt 2
  else if i == 0 && j == 2 && k == 0 then RatQ.ofInt (-2)
  else if i == 2 && j == 1 && k == 1 then RatQ.ofInt (-2)
  else if i == 1 && j == 2 && k == 1 then RatQ.ofInt 2
  else 0

/-- Killing form matrix `κ_{ij} = tr(ad_{e_i} ∘ ad_{e_j})` over `ℚ`. -/
def killingMatrix (n : Nat) (c : Nat → Nat → Nat → RatQ) : MatQ :=
  fun i j => sumRatQ n (fun a => sumRatQ n (fun b => c i a b * c j b a))

/-- `3 × 3` determinant over `ℚ`. -/
def det3Q (M : MatQ) : RatQ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Lie algebra isomorphism over `ℚ` between two rank-`n` Lie algebras via `P ∈ GL_n(ℚ)`. -/
def AreLieIsoQ (n : Nat) (c₁ c₂ : Nat → Nat → Nat → RatQ) : Prop :=
  ∃ P : MatQ, IsInvMatQ n P ∧
    ∀ i j r : Nat, i < n → j < n → r < n →
      ratEq (sumRatQ n (fun m => c₁ i j m * P r m))
            (sumRatQ n (fun a => sumRatQ n (fun b => P a i * P b j * c₂ a b r)))

/-- 2-step nilpotency of the special fiber over `𝔽_p`:
`[e_i, [e_j, e_k]] ≡ 0 (mod p)` for all `i, j, k < n`, and the bracket is nonzero mod `p`. -/
def IsTwoStepNilpotentMod (p n : Nat) (c : Nat → Nat → Nat → RatQ) : Prop :=
  (∀ i j k r : Nat, i < n → j < n → k < n → r < n →
    sumMod p n (fun m => (redMod p (c j k m) * redMod p (c i m r)) % p) = 0) ∧
  (∃ i j k : Nat, i < n ∧ j < n ∧ k < n ∧ redMod p (c i j k) ≠ 0)

end ConcreteWitness

/-- Main Theorem (`mo-362494`):
1. **Universal DVR Chevalley–Eilenberg Theorem**: For any prime `p` and any rank-`n` free
   Lie algebra family `c` over the DVR `ℤ_{(p)}`:
   (a) The Chevalley–Eilenberg matrices satisfy `d^{q+1} ∘ d^q = 0` for all `q`;
   (b) Every `d^q` admits a Smith Normal Form over `ℤ_{(p)}`;
   (c) Generic-fiber and special-fiber Betti numbers `b_gen(q)` and `b_spec(q)` exist
       uniquely for every `q`, and satisfy the exact Universal Coefficient jump formula
       `b_spec(q) = b_gen(q) + τ_{q-1} + τ_q` (hence upper semicontinuity
       `b_spec(q) ≥ b_gen(q)`), the exact torsion-free equality criterion
       `(∀ q, b_spec(q) = b_gen(q)) ↔ (∀ q, τ_q = 0)`, and Euler characteristic
       invariance `∑_{q=0}^n (-1)^q b_spec(q) = ∑_{q=0}^n (-1)^q b_gen(q) = (if n = 0 then 1 else 0)`.
2. **Concrete Reductive-to-Nilpotent Witness**: For every odd prime `p` (`p ≥ 3`), the
   contraction family `sl2Contraction p` over `ℤ_{(p)}` is a valid Lie algebra family
   whose generic fiber is isomorphic to `sl₂(ℚ)` with nondegenerate Killing form
   `det(κ) = -128 p⁴`, whose special fiber is non-abelian 2-step nilpotent (`𝔥₃(𝔽_p)`),
   with generic Betti numbers `(1, 0, 0, 1)`, special Betti numbers `(1, 2, 2, 1)`, and
   exact `p`-torsion jumps `τ₀ = 0, τ₁ = 2, τ₂ = 0`. -/
theorem main :
    (∀ (p n : Nat) (c : Nat → Nat → Nat → RatQ),
      IsPrimeNat p →
      IsLieAlgFamily p n c →
      (∀ q : Nat,
        MatEqQ (binom n (q + 2)) (binom n q)
          (matMulQ (binom n (q + 1)) (ceMatrix n c (q + 1)) (ceMatrix n c q)) matZeroQ) ∧
      (∀ q : Nat, ∃ (ρ : Nat) (exps : Nat → Nat),
        HasSNF p (binom n (q + 1)) (binom n q) (ceMatrix n c q) ρ exps) ∧
      (∀ q b₁ b₂ : Nat, IsGenericBetti n c q b₁ → IsGenericBetti n c q b₂ → b₁ = b₂) ∧
      (∀ q b₁ b₂ : Nat, IsSpecialBetti p n c q b₁ → IsSpecialBetti p n c q b₂ → b₁ = b₂) ∧
      (∃ (bGen bSpec τ : Nat → Nat),
        (∀ q : Nat, IsGenericBetti n c q (bGen q)) ∧
        (∀ q : Nat, IsSpecialBetti p n c q (bSpec q)) ∧
        (∀ q : Nat, IsTorsionJump p n c q (τ q)) ∧
        (∀ q : Nat, bSpec q = bGen q + (if q = 0 then 0 else τ (q - 1)) + τ q) ∧
        (∀ q : Nat, bGen q ≤ bSpec q) ∧
        ((∀ q : Nat, bSpec q = bGen q) ↔ (∀ q : Nat, τ q = 0)) ∧
        altSumInt (n + 1) bSpec = altSumInt (n + 1) bGen ∧
        altSumInt (n + 1) bGen = (if n = 0 then 1 else 0))) ∧
    (∀ (p : Nat), IsPrimeNat p → 3 ≤ p →
      IsLieAlgFamily p 3 (sl2Contraction p) ∧
      AreLieIsoQ 3 (sl2Contraction p) sl2Std ∧
      ratEq (det3Q (killingMatrix 3 (sl2Contraction p))) (RatQ.ofInt (-128 * (p : Int) * (p : Int) * (p : Int) * (p : Int))) ∧
      IsTwoStepNilpotentMod p 3 (sl2Contraction p) ∧
      IsGenericBetti 3 (sl2Contraction p) 0 1 ∧
      IsGenericBetti 3 (sl2Contraction p) 1 0 ∧
      IsGenericBetti 3 (sl2Contraction p) 2 0 ∧
      IsGenericBetti 3 (sl2Contraction p) 3 1 ∧
      IsSpecialBetti p 3 (sl2Contraction p) 0 1 ∧
      IsSpecialBetti p 3 (sl2Contraction p) 1 2 ∧
      IsSpecialBetti p 3 (sl2Contraction p) 2 2 ∧
      IsSpecialBetti p 3 (sl2Contraction p) 3 1 ∧
      IsTorsionJump p 3 (sl2Contraction p) 0 0 ∧
      IsTorsionJump p 3 (sl2Contraction p) 1 2 ∧
      IsTorsionJump p 3 (sl2Contraction p) 2 0) := by
  sorry

end OMA.S_mo_362494
