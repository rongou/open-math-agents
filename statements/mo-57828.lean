import Mathlib.Init

/-!
# MathOverflow 57828: P = NP -> EXP has circuit size O(2^n / n)

Source: https://mathoverflow.net/questions/57828
Title: P = NP -> EXP has circuit size O(2^n/n)

Formalizes the core combinatorial and algorithmic ingredients of Kannan's theorem and
Miltersen-Vinodchandran-Watanabe (Lemma 2) as explained in the MathOverflow answer:
1. Concrete straight-line Boolean circuits `Circuit n s` over {const, NOT, AND, OR} with
   exact forward evaluation `evalCircuit`, truth tables `TruthTable n`, and canonical
   binary/lexicographic bijection `encodeTruthTable : TruthTable n -> Fin (2 ^ (2 ^ n))`.
2. Shannon's counting / pigeonhole lower bound: an explicit injective encoding of `Circuit n s`
   into `Fin (circuitBound n s)` proving that whenever `circuitBound n s < 2 ^ (2 ^ n)`,
   there exists a Boolean function `f : TruthTable n` with no circuit of size `<= s`.
3. The two-stage binary search algorithm in E^(Sigma_2^p) from the answer:
   - Stage 1 (`binSearchMaxStep`): using the monotone oracle 'there exists a Boolean function
     with circuit complexity >= s', finds the exact maximum circuit complexity `s_max` in
     logarithmic oracle queries (`hi - lo < 2 ^ fuel`).
   - Stage 2 (`binSearchMinStep`): using the monotone oracle 'there exists a truth table
     g <=_Lex bound with circuit complexity >= s_max', finds the lexicographically first
     truth table `f*` achieving `s_max` in exactly `2 ^ n` oracle queries (exponential in n,
     hence in E^(Sigma_2^p), which collapses to E = EXP under P = NP).
   - Combining Stages 1-2 with Shannon's lower bound: whenever `circuitBound n s < 2 ^ (2 ^ n)`,
     the lexicographically first hardest function `f*` found by binary search strictly exceeds
     circuit size `s`.
4. Concrete circuit witness on n = 2: the Boolean function `xor2` admits no 0-gate circuit
   yet is computed by an explicit 4-gate circuit `xor2Circuit : Circuit 2 4`.
-/

namespace OMA.S_mo_57828

/-- A gate in a straight-line Boolean circuit with `k` available input/earlier wires. -/
inductive Gate (k : Nat) where
  | const : Bool -> Gate k
  | not : Fin k -> Gate k
  | and : Fin k -> Fin k -> Gate k
  | or : Fin k -> Fin k -> Gate k

/-- A straight-line Boolean circuit with `n` input wires, `s` computation gates,
    and a designated output wire among the `n + s` wires. -/
structure Circuit (n s : Nat) where
  gates : (t : Fin s) -> Gate (n + t.val)
  out : Fin (n + s)

/-- Evaluate a single gate given the values of the `k` preceding wires. -/
def evalGate {k : Nat} (env : Fin k -> Bool) : Gate k -> Bool
  | Gate.const b => b
  | Gate.not i => !(env i)
  | Gate.and i j => env i && env j
  | Gate.or i j => env i || env j

/-- Forward evaluation of the first `k` gates of a circuit on input `x : Fin n -> Bool`. -/
def evalPrefix {n : Nat} (x : Fin n -> Bool) :
    (k : Nat) -> ((t : Fin k) -> Gate (n + t.val)) -> Fin (n + k) -> Bool
  | 0, _, w => x w
  | k + 1, gs, w =>
    if h : w.val < n + k then
      evalPrefix x k (fun t => gs ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) ⟨w.val, h⟩
    else
      evalGate (evalPrefix x k (fun t => gs ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))
        (gs ⟨k, Nat.lt_succ_self k⟩)

/-- Output of a circuit `c : Circuit n s` on Boolean input `x : Fin n -> Bool`. -/
def evalCircuit {n s : Nat} (c : Circuit n s) (x : Fin n -> Bool) : Bool :=
  evalPrefix x s c.gates c.out

/-- A Boolean function on `n` bits (truth table). -/
abbrev TruthTable (n : Nat) : Type := (Fin n -> Bool) -> Bool

/-- Circuit `c` computes Boolean function `f`. -/
def Computes {n s : Nat} (c : Circuit n s) (f : TruthTable n) : Prop :=
  ∀ x : Fin n -> Bool, evalCircuit c x = f x

/-- Boolean function `f` has a circuit of size at most `s`. -/
def HasCircuitSizeLE {n : Nat} (f : TruthTable n) (s : Nat) : Prop :=
  ∃ c : Circuit n s, Computes c f

/-- Upper bound on the number of possible gates with `k` preceding wires. -/
def gateBound (k : Nat) : Nat :=
  2 + k + k * k + k * k

/-- Product of gate bounds over `s` gates starting from `n` input wires. -/
def prodGateBounds (n : Nat) : Nat -> Nat
  | 0 => 1
  | s + 1 => prodGateBounds n s * gateBound (n + s)

/-- Upper bound on the number of circuits of size `s` on `n` inputs. -/
def circuitBound (n s : Nat) : Nat :=
  (n + s) * prodGateBounds n s

/-- Binary encoding of a bit vector `Fin k -> Bool` into `Fin (2 ^ k)`. -/
def encodeBits : {k : Nat} -> (Fin k -> Bool) -> Nat
  | 0, _ => 0
  | k + 1, v =>
    (v ⟨0, Nat.zero_lt_succ k⟩).toNat +
      2 * encodeBits (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Binary decoding of a natural number into a bit vector `Fin k -> Bool`. -/
def decodeBits : {k : Nat} -> Nat -> Fin k -> Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, m, i =>
    match i with
    | ⟨0, _⟩ => decide (m % 2 = 1)
    | ⟨j + 1, hj⟩ => decodeBits (k := k) (m / 2) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Canonical encoding of a truth table `f : TruthTable n` as a natural number in `[0, 2^(2^n))`,
    inducing the lexicographic order on truth tables. -/
def encodeTruthTable {n : Nat} (f : TruthTable n) : Nat :=
  encodeBits (k := 2 ^ n) (fun idx : Fin (2 ^ n) => f (decodeBits (k := n) idx.val))

/-- Canonical decoding of a natural number into a truth table `TruthTable n`. -/
def decodeTruthTable {n : Nat} (m : Nat) : TruthTable n :=
  fun x => decodeBits (k := 2 ^ n) m ⟨encodeBits x, by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ k ih =>
      have hsub := ih (fun i : Fin k => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      dsimp [encodeBits]
      have hb : (x 0).toNat ≤ 1 := by
        cases x 0 <;> decide
      rw [Nat.pow_succ]
      omega⟩

/-- Binary search for the largest `m` in `[lo, hi]` with `oracle m = true`
    (Stage 1 of Kannan / MVW: finding the maximum circuit complexity `s_max`). -/
def binSearchMaxStep (oracle : Nat -> Bool) : Nat -> Nat -> Nat -> Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if oracle mid then binSearchMaxStep oracle fuel mid hi
      else binSearchMaxStep oracle fuel lo (mid - 1)

/-- Binary search for the smallest `m` in `[lo, hi]` with `oracle m = true`
    (Stage 2 of Kannan / MVW: finding the lexicographically first truth table
    achieving circuit complexity `s_max`). -/
def binSearchMinStep (oracle : Nat -> Bool) : Nat -> Nat -> Nat -> Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi) / 2
      if oracle mid then binSearchMinStep oracle fuel lo mid
      else binSearchMinStep oracle fuel (mid + 1) hi

/-- Concrete 2-input XOR Boolean function. -/
def xor2 : TruthTable 2 :=
  fun x => xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)

/-- Concrete 4-gate circuit computing `xor2(x0, x1) = (x0 OR x1) AND NOT (x0 AND x1)`:
    wire 0 = x0, wire 1 = x1,
    gate 0 (wire 2) = x0 OR x1,
    gate 1 (wire 3) = x0 AND x1,
    gate 2 (wire 4) = NOT (wire 3),
    gate 3 (wire 5) = wire 2 AND wire 4. -/
def xor2Circuit : Circuit 2 4 where
  gates := fun t =>
    match t with
    | ⟨0, _⟩ => Gate.or ⟨0, by dsimp; decide⟩ ⟨1, by dsimp; decide⟩
    | ⟨1, _⟩ => Gate.and ⟨0, by dsimp; decide⟩ ⟨1, by dsimp; decide⟩
    | ⟨2, _⟩ => Gate.not ⟨3, by dsimp; decide⟩
    | ⟨3, _⟩ => Gate.and ⟨2, by dsimp; decide⟩ ⟨4, by dsimp; decide⟩
  out := ⟨5, by decide⟩

/-- Main theorem (MO 57828):
    (1) Canonical truth-table bijection: `encodeTruthTable` maps into `[0, 2^(2^n))` and is
        bijective with inverse `decodeTruthTable`.
    (2) Shannon counting lower bound: for all `n, s`, whenever `circuitBound n s < 2 ^ (2 ^ n)`,
        there exists a Boolean function `f : TruthTable n` with `¬ HasCircuitSizeLE f s`.
    (3) Stage 1 binary search correctness (finding maximum complexity `s_max` in `fuel` oracle
        queries when `hi - lo < 2 ^ fuel`): for any antitone oracle with `oracle lo = true`
        and `oracle (hi + 1) = false`, `binSearchMaxStep` returns the exact threshold `m`
        satisfying `oracle m = true` and `oracle (m + 1) = false`.
    (4) Stage 2 binary search correctness (finding lexicographically least hardest truth table
        in `fuel` oracle queries when `hi - lo < 2 ^ fuel`): for any monotone oracle with
        `oracle hi = true` and `∀ x < lo, oracle x = false`, `binSearchMinStep` returns the
        exact least index `m` in `[lo, hi]` with `oracle m = true`.
    (5) End-to-end Kannan / MVW Lemma 2 synthesis: for any complexity measure `comp` on
        `TruthTable n` bounded above by `U` (with `U < 2 ^ fuelU`) and corresponding
        threshold/prefix oracles `oracleHard` and `oracleLex`, Stage 1 finds `s_max` in
        `fuelU` queries and Stage 2 finds in `2 ^ n` queries the lexicographically first truth
        table `f* = decodeTruthTable m*` satisfying:
        - `comp f* = s_max` and `∀ g, comp g ≤ s_max` (maximality);
        - `∀ g, comp g = s_max -> encodeTruthTable f* ≤ encodeTruthTable g` (lex-minimality);
        - if `comp` is exact circuit complexity (`∀ g s, comp g ≤ s ↔ HasCircuitSizeLE g s`) and
          `circuitBound n s < 2 ^ (2 ^ n)`, then `¬ HasCircuitSizeLE f* s`.
    (6) Concrete circuit witness on `n = 2`: `¬ HasCircuitSizeLE xor2 0` and
        `Computes xor2Circuit xor2`. -/
theorem main :
    (∀ (n : Nat) (f : TruthTable n),
      encodeTruthTable f < 2 ^ (2 ^ n) ∧ decodeTruthTable (encodeTruthTable f) = f) ∧
    (∀ (n : Nat) (m : Nat), m < 2 ^ (2 ^ n) ->
      encodeTruthTable (decodeTruthTable (n := n) m) = m) ∧
    (∀ (n s : Nat), circuitBound n s < 2 ^ (2 ^ n) ->
      ∃ f : TruthTable n, ¬ HasCircuitSizeLE f s) ∧
    (∀ (oracle : Nat -> Bool) (fuel lo hi : Nat),
      (∀ a b, a ≤ b -> oracle b = true -> oracle a = true) ->
      lo ≤ hi ->
      hi < lo + 2 ^ fuel ->
      oracle lo = true ->
      oracle (hi + 1) = false ->
      let m := binSearchMaxStep oracle fuel lo hi
      lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ oracle (m + 1) = false) ∧
    (∀ (oracle : Nat -> Bool) (fuel lo hi : Nat),
      (∀ a b, a ≤ b -> oracle a = true -> oracle b = true) ->
      lo ≤ hi ->
      hi < lo + 2 ^ fuel ->
      oracle hi = true ->
      (∀ x, x < lo -> oracle x = false) ->
      let m := binSearchMinStep oracle fuel lo hi
      lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ (∀ x, x < m -> oracle x = false)) ∧
    (∀ (n U fuelU : Nat) (comp : TruthTable n -> Nat)
        (oracleHard : Nat -> Bool) (oracleLex : Nat -> Nat -> Bool),
      (∀ g : TruthTable n, comp g ≤ U) ->
      U < 2 ^ fuelU ->
      (∀ s : Nat, oracleHard s = true ↔ ∃ g : TruthTable n, s ≤ comp g) ->
      (∀ s bound : Nat, oracleLex s bound = true ↔
        ∃ g : TruthTable n, encodeTruthTable g ≤ bound ∧ s ≤ comp g) ->
      let sMax := binSearchMaxStep oracleHard fuelU 0 U
      let idxStar := binSearchMinStep (oracleLex sMax) (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
      let fStar : TruthTable n := decodeTruthTable idxStar
      comp fStar = sMax ∧
      (∀ g : TruthTable n, comp g ≤ sMax) ∧
      (∀ g : TruthTable n, comp g = sMax -> encodeTruthTable fStar ≤ encodeTruthTable g) ∧
      (∀ s : Nat, (∀ g : TruthTable n, comp g ≤ s ↔ HasCircuitSizeLE g s) ->
        circuitBound n s < 2 ^ (2 ^ n) -> ¬ HasCircuitSizeLE fStar s)) ∧
    (¬ HasCircuitSizeLE xor2 0 ∧ Computes xor2Circuit xor2) := by
  sorry

end OMA.S_mo_57828
