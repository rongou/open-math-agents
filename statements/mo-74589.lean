import Mathlib.Logic.Basic

/-!
# IP[poly] vs AM[poly] and PSPACE = AM[poly] (MO-74589)

Why does the public-coin structure of Shamir's `IP` protocol for `#SAT_D` and `TQBF` place
sum-check and QBF arithmetization directly inside public-coin `AM[poly]`? We formalize four
bridged theorems establishing the exact mathematical mechanism:

1. **Constructive Modular Polynomial Root Bound (1D Schwartz–Zippel over `𝔽_p`)**:
   For any prime `p` (`1 < p` with Euclid's lemma) and any nonzero polynomial `cs : List Nat`
   of degree `≤ d` (length `≤ d + 1`), the number of roots `r : Fin p` of `evalPolyMod p cs r`
   is at most `d`.
2. **Public-Coin Sum-Check Protocol (`#SAT_D` / Multilinear Sum-Check ∈ `AM[n]`)**:
   For an `n`-variable function `g` of individual degree `≤ d` over `𝔽_p` (`p` prime) where the
   verifier sends all random coins `r_i ∈ Fin p` openly (zero hidden coins):
   - **Perfect Completeness**: if `boolSum p n g = H % p`, there exists an honest adaptive
     public-coin prover accepted on all `p^n` coin sequences (`sumCheckCount = p^n`).
   - **Exact Quantitative Soundness**: if `boolSum p n g ≠ H % p`, then for **every** adaptive
     prover `P`, `p * sumCheckCount p d n g H P ≤ n * d * p^n` (acceptance probability `≤ n·d / p`).
3. **Exact QBF Arithmetization & Shamir's Degree-1 Linearization Operator**:
   - For any Quantified Boolean Formula `Φ : QBF` and Boolean environment `ρ : Nat → Bool`,
     the arithmetization `arithQBF Φ ρ` equals `1` if `evalQBF Φ ρ = true` and `0` otherwise.
   - Shamir's linearization operator `L(P)(x) = (1 - x) P(0) + x P(1)` preserves exact values on
     `{0, 1}` while reducing any polynomial of arbitrary degree to degree `≤ 1`.
4. **Game-Tree PSPACE Evaluation & Concrete `AM[n]` Sum-Check Instantiation**:
   - For any `k`-round public-coin interactive protocol (`AM[k]`) over coins `Fin R` and messages
     `Fin M`, the exact recursive game-tree evaluator `amOptCount` computes the exact maximum
     acceptance count over all adaptive prover strategies (`∀ P, amCount P ≤ amOptCount` and
     `∃ P*, amCount P* = amOptCount`), placing `AM[poly] ⊆ PSPACE`.
   - Instantiating the Sum-Check verifier directly as a concrete `AMVerifier p (p ^ (d + 1)) n`
     (`sumCheckAMVerifier`) via base-`p` polynomial decoding yields exact `amOptCount` completeness
     (`amOptCount = p^n`) and quantitative soundness (`p * amOptCount ≤ n * d * p^n`).
-/

namespace OMA.S_mo_74589

/-- Primality predicate on `p : Nat`: `1 < p` and Euclid's lemma modulo `p`. -/
def IsPrimeMod (p : Nat) : Prop :=
  1 < p ∧ ∀ a b : Nat, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0

/-- Horner evaluation of a univariate polynomial `cs : List Nat` modulo `p`. -/
def evalPolyMod (p : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => (c + x * evalPolyMod p rest x) % p

/-- Predicate that all coefficients of `cs` vanish modulo `p`. -/
def allZeroMod (p : Nat) : List Nat → Prop
  | [] => True
  | c :: rest => c % p = 0 ∧ allZeroMod p rest

/-- Sum of `f : Fin m → Nat` over `0, …, m - 1`. -/
def finSumNat : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => finSumNat m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

/-- Count of `r : Fin p` satisfying `P r = true`. -/
def countFin (p : Nat) (P : Fin p → Bool) : Nat :=
  finSumNat p (fun r => if P r then 1 else 0)

/-- `n`-tuple of public random coins in `Fin p`. -/
def CoinVec (p : Nat) : Nat → Type
  | 0 => Unit
  | n + 1 => Fin p × CoinVec p n

/-- Adaptive `n`-round public-coin sum-check prover over `Fin p`. -/
def SumCheckProver (p : Nat) : Nat → Type
  | 0 => Unit
  | n + 1 => List Nat × (Fin p → SumCheckProver p n)

/-- Boolean hypercube sum `∑_{x ∈ {0, 1}^n} g(x) (mod p)`. -/
def boolSum (p : Nat) (hp : 1 < p) : (n : Nat) → (CoinVec p n → Nat) → Nat
  | 0, g => g () % p
  | n + 1, g =>
    (boolSum p hp n (fun r' => g (⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩, r')) +
     boolSum p hp n (fun r' => g (⟨1, hp⟩, r'))) % p

/-- Individual degree `≤ d` condition: at every round, the partial Boolean sum as a function of
the current coordinate is given by a univariate polynomial of length `≤ d + 1` modulo `p`. -/
def HasIndivDeg (p d : Nat) (hp : 1 < p) : (n : Nat) → (CoinVec p n → Nat) → Prop
  | 0, _ => True
  | n + 1, g =>
    (∃ s : List Nat, s.length ≤ d + 1 ∧
      ∀ r : Fin p, evalPolyMod p s r.val = boolSum p hp n (fun r' => g (r, r'))) ∧
    (∀ r : Fin p, HasIndivDeg p d hp n (fun r' => g (r, r')))

/-- Exact number of public coin sequences in `(Fin p)^n` accepted by the sum-check verifier. -/
def sumCheckCount (p d : Nat) : (n : Nat) → (CoinVec p n → Nat) → Nat → SumCheckProver p n → Nat
  | 0, g, H, _ => if g () % p = H % p then 1 else 0
  | n + 1, g, H, (s, next) =>
    if s.length ≤ d + 1 ∧ (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p then
      finSumNat p (fun r => sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r))
    else
      0

/-- Quantified Boolean Formula (QBF) abstract syntax tree. -/
inductive QBF : Type
  | var : Nat → QBF
  | not : QBF → QBF
  | and : QBF → QBF → QBF
  | or : QBF → QBF → QBF
  | all : Nat → QBF → QBF
  | ex : Nat → QBF → QBF

/-- Update a Boolean environment at variable `v`. -/
def envSet {α : Type} (ρ : Nat → α) (v : Nat) (val : α) (u : Nat) : α :=
  if u = v then val else ρ u

/-- Exact Boolean evaluation of a QBF under environment `ρ : Nat → Bool`. -/
def evalQBF : QBF → (Nat → Bool) → Bool
  | QBF.var v, ρ => ρ v
  | QBF.not φ, ρ => !(evalQBF φ ρ)
  | QBF.and φ ψ, ρ => evalQBF φ ρ && evalQBF ψ ρ
  | QBF.or φ ψ, ρ => evalQBF φ ρ || evalQBF ψ ρ
  | QBF.all v φ, ρ => evalQBF φ (envSet ρ v false) && evalQBF φ (envSet ρ v true)
  | QBF.ex v φ, ρ => evalQBF φ (envSet ρ v false) || evalQBF φ (envSet ρ v true)

/-- Exact integer arithmetization of a QBF under `ρ : Nat → Int`. -/
def arithQBF : QBF → (Nat → Int) → Int
  | QBF.var v, ρ => ρ v
  | QBF.not φ, ρ => 1 - arithQBF φ ρ
  | QBF.and φ ψ, ρ => arithQBF φ ρ * arithQBF ψ ρ
  | QBF.or φ ψ, ρ => 1 - (1 - arithQBF φ ρ) * (1 - arithQBF ψ ρ)
  | QBF.all v φ, ρ => arithQBF φ (envSet ρ v 0) * arithQBF φ (envSet ρ v 1)
  | QBF.ex v φ, ρ => 1 - (1 - arithQBF φ (envSet ρ v 0)) * (1 - arithQBF φ (envSet ρ v 1))

/-- Shamir's degree-1 linearization operator `L(f)(x) = (1 - x) f(0) + x f(1)`. -/
def shamirLin (f : Int → Int) (x : Int) : Int :=
  (1 - x) * f 0 + x * f 1

/-- Adaptive `k`-round public-coin AM prover over coins `Fin R` and messages `Fin M`. -/
def AMProver (R M : Nat) : Nat → Type
  | 0 => Unit
  | k + 1 => Fin M × (Fin R → AMProver R M k)

/-- `k`-round public-coin verifier predicate taking message/coin transcript. -/
def AMVerifier (R M : Nat) : Nat → Type
  | 0 => Bool
  | k + 1 => Fin M → Fin R → AMVerifier R M k

/-- Exact number of coin tuples in `(Fin R)^k` on which prover `P` makes verifier `V` accept. -/
def amCount (R M : Nat) : (k : Nat) → AMVerifier R M k → AMProver R M k → Nat
  | 0, v, _ => Bool.toNat v
  | k + 1, v, (m, next) => finSumNat R (fun r => amCount R M k (v m r) (next r))

/-- Maximum of `f : Fin M → Nat` over `0, …, M - 1` (0 when `M = 0`). -/
def finMaxNat : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => Nat.max (finMaxNat M (fun i => f i.castSucc)) (f ⟨M, Nat.lt_succ_self M⟩)

/-- Exact PSPACE-computable game-tree optimal acceptance count of an `AM[k]` verifier. -/
def amOptCount (R M : Nat) : (k : Nat) → AMVerifier R M k → Nat
  | 0, v => Bool.toNat v
  | k + 1, v => finMaxNat M (fun m => finSumNat R (fun r => amOptCount R M k (v m r)))

/-- Base-`p` decoding of a natural number into a polynomial of length `len` with coefficients
in `0, …, p - 1`. -/
def decodePoly (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, code => (code % p) :: decodePoly p len (code / p)

/-- Always-rejecting `k`-round public-coin AM verifier. -/
def amReject (R M : Nat) : (k : Nat) → AMVerifier R M k
  | 0 => false
  | k + 1 => fun _ _ => amReject R M k

/-- Concrete `n`-round public-coin `AMVerifier p (p ^ (d + 1)) n` instantiating the Sum-Check
protocol by decoding each prover message `m : Fin (p ^ (d + 1))` into a degree-`≤ d` polynomial. -/
def sumCheckAMVerifier (p d : Nat) : (n : Nat) → (CoinVec p n → Nat) → Nat → AMVerifier p (p ^ (d + 1)) n
  | 0, g, H => decide (g () % p = H % p)
  | n + 1, g, H => fun m r =>
      let s := decodePoly p (d + 1) m.val
      if (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p then
        sumCheckAMVerifier p d n (fun r' => g (r, r')) (evalPolyMod p s r.val)
      else
        amReject p (p ^ (d + 1)) n

/-- Main theorem for MO-74589 (`IP[poly]` vs `AM[poly]`):
(1) Constructive modular 1D Schwartz–Zippel root bound over prime `p`;
(2) Public-coin sum-check perfect completeness (`sumCheckCount = p^n`) and exact quantitative
    soundness (`p * sumCheckCount ≤ n * d * p^n`) for every adaptive prover;
(3) Exact QBF arithmetization soundness and Shamir's degree-1 linearization operator;
(4) Exact PSPACE game-tree optimal acceptance count for `AM[k]` (`∀ P, amCount ≤ amOptCount` and
    `∃ P*, amCount P* = amOptCount`), and concrete instantiation of Sum-Check as `sumCheckAMVerifier`
    achieving `amOptCount = p^n` under completeness and `p * amOptCount ≤ n * d * p^n` under
    soundness. -/
theorem main :
    -- Part 1: 1D Schwartz-Zippel root bound over prime p
    (∀ (p d : Nat) (cs : List Nat),
      IsPrimeMod p → cs.length ≤ d + 1 → ¬ allZeroMod p cs →
      countFin p (fun r => decide (evalPolyMod p cs r.val = 0)) ≤ d) ∧
    -- Part 2: Public-coin sum-check completeness and soundness
    (∀ (p d n : Nat) (hp : IsPrimeMod p) (g : CoinVec p n → Nat) (H : Nat),
      HasIndivDeg p d hp.1 n g →
      (boolSum p hp.1 n g = H % p →
        ∃ P : SumCheckProver p n, sumCheckCount p d n g H P = p ^ n) ∧
      (boolSum p hp.1 n g ≠ H % p →
        ∀ P : SumCheckProver p n, p * sumCheckCount p d n g H P ≤ n * d * p ^ n)) ∧
    -- Part 3: Exact QBF arithmetization & Shamir linearization
    ((∀ (φ : QBF) (ρ : Nat → Bool),
        arithQBF φ (fun v => if ρ v then 1 else 0) = if evalQBF φ ρ then 1 else 0) ∧
     (∀ (f : Int → Int),
        shamirLin f 0 = f 0 ∧ shamirLin f 1 = f 1 ∧
        ∃ a b : Int, ∀ x : Int, shamirLin f x = a + b * x)) ∧
    -- Part 4: Exact game-tree evaluation for AM[k] & concrete Sum-Check AM[n] instantiation
    ((∀ (R M k : Nat) (hM : 0 < M) (V : AMVerifier R M k),
        (∀ P : AMProver R M k, amCount R M k V P ≤ amOptCount R M k V) ∧
        (∃ P : AMProver R M k, amCount R M k V P = amOptCount R M k V)) ∧
     (∀ (p d n : Nat) (hp : IsPrimeMod p) (g : CoinVec p n → Nat) (H : Nat),
        HasIndivDeg p d hp.1 n g →
        (boolSum p hp.1 n g = H % p →
          amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) = p ^ n) ∧
        (boolSum p hp.1 n g ≠ H % p →
          p * amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) ≤ n * d * p ^ n))) := by
  sorry

end OMA.S_mo_74589
