import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_462618

/-!
# Cartier–Foata Enumeration, Masterball / Globe A/B Permutation Groups, and Manin Matrices

This file formalizes the core mathematical content of MathOverflow 462618:
1. Cartier–Foata trace monoids (partially commutative monoids), their canonical
   Foata normal form bijection, and the exact Cartier–Foata generating function
   identity `cliquePoly I * foataCount I = 1` in `ℤ[[t]]`.
2. The Cartier–Foata Cayley-graph volume / diameter lower bound for any group
   or monoid action whose generators respect an independence relation `I`.
3. The concrete Masterball / Globe `A/B` permutation group on `(A + 1) × (2 B)`
   tiles with commuting latitude rotations `r_0, …, r_A` of order `2 B` and
   half-globe flip involutions `f_0, …, f_{2B-1}` (with opposite flips commuting),
   together with exact closed-form clique polynomials `(1 - t)^{A+1} - 2 B t`
   and `(1 - t)^{A+1} - 2 B t + B t^2`.
4. Manin matrices strictly generalizing Cartier–Foata row-commuting matrices
   and satisfying the non-commutative `2 × 2` column-determinant Cramer identity.
-/

/-- A symmetric, irreflexive independence (commutation) relation on `Fin N`. -/
def IsIndep {N : Nat} (I : Fin N → Fin N → Bool) : Prop :=
  (∀ a : Fin N, I a a = false) ∧ (∀ a b : Fin N, I a b = I b a)

/-- One adjacent commutation swap in the partially commutative monoid `M(Fin N, I)`. -/
inductive TraceStep {N : Nat} (I : Fin N → Fin N → Bool) : List (Fin N) → List (Fin N) → Prop where
  | swap (p q : List (Fin N)) (a b : Fin N) (h : I a b = true) :
      TraceStep I (p ++ a :: b :: q) (p ++ b :: a :: q)

/-- The Cartier–Foata trace monoid `M(Fin N, I)` as the quotient of words by `TraceStep I`. -/
def Trace {N : Nat} (I : Fin N → Fin N → Bool) : Type :=
  Quot (TraceStep I)

/-- Word length descends to the trace monoid. -/
def traceLen {N : Nat} {I : Fin N → Fin N → Bool} : Trace I → Nat :=
  Quot.lift List.length (by
    intro u v h
    cases h with
    | swap p q a b _ =>
      simp only [List.length_append, List.length_cons])

/-- A strictly sorted list of letters in `Fin N` whose distinct elements pairwise commute under `I`. -/
def IsClique {N : Nat} (I : Fin N → Fin N → Bool) : List (Fin N) → Prop
  | [] => True
  | a :: cs => (∀ b ∈ cs, a.val < b.val ∧ I a b = true) ∧ IsClique I cs

/-- Recursive helper enumerating all `I`-cliques supported on `{k, …, N - 1}`. -/
def cliquesFrom {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) : List (List (Fin N)) :=
  if h : k < N then
    let rest := cliquesFrom I (k + 1)
    let a : Fin N := ⟨k, h⟩
    rest ++ (rest.filter (fun cs => cs.all (fun b => I a b))).map (a :: ·)
  else
    [[]]
termination_by N - k

/-- Complete duplicate-free list of all `I`-cliques in `Fin N`. -/
def allCliques {N : Nat} (I : Fin N → Fin N → Bool) : List (List (Fin N)) :=
  cliquesFrom I 0

/-- Signed clique polynomial coefficient `[t^k] μ_I(t) = (-1)^k · #{I-cliques of size k}`. -/
def cliquePoly {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) : Int :=
  let cnt : Int := (((allCliques I).filter (fun c => c.length == k)).length : Int)
  if k % 2 = 0 then cnt else -cnt

/-- Block `C₁` blocks `C₂` if every letter in `C₂` fails to commute with some letter in `C₁`. -/
def IsBlocked {N : Nat} (I : Fin N → Fin N → Bool) (C₁ C₂ : List (Fin N)) : Prop :=
  ∀ b ∈ C₂, ∃ a ∈ C₁, I a b = false

/-- A valid Cartier–Foata normal form: a list of non-empty `I`-cliques with adjacent blocking. -/
def IsFoataWord {N : Nat} (I : Fin N → Fin N → Bool) : List (List (Fin N)) → Prop
  | [] => True
  | [C] => C ≠ [] ∧ IsClique I C
  | C₁ :: C₂ :: rest =>
      C₁ ≠ [] ∧ IsClique I C₁ ∧ IsBlocked I C₁ C₂ ∧ IsFoataWord I (C₂ :: rest)

/-- Decidable check for whether every element of `C₂` is blocked by some element of `C₁`. -/
def isBlockedBool {N : Nat} (I : Fin N → Fin N → Bool) (C₁ C₂ : List (Fin N)) : Bool :=
  C₂.all (fun b => C₁.any (fun a => !(I a b)))

/-- Non-empty `I`-cliques of size `s` (for `s ≥ 1`). -/
def cliquesOfSize {N : Nat} (I : Fin N → Fin N → Bool) (s : Nat) : List (List (Fin N)) :=
  (allCliques I).filter (fun c => c.length == s)

/-- Enumerate all valid Cartier–Foata normal forms of total length `k` whose first block
(if any) is blocked by `prev` (when `prev ≠ []`). -/
def foataWordsAux {N : Nat} (I : Fin N → Fin N → Bool) (prev : List (Fin N)) :
    Nat → List (List (List (Fin N)))
  | 0 => [[]]
  | k + 1 =>
    (List.range (k + 1)).flatMap (fun j =>
      let s := j + 1
      let cands := (cliquesOfSize I s).filter (fun C => prev.isEmpty || isBlockedBool I prev C)
      cands.flatMap (fun C =>
        (foataWordsAux I C (k - j)).map (C :: ·)))
termination_by n => n
decreasing_by omega

/-- Complete duplicate-free enumeration of all Cartier–Foata normal forms of length `k`. -/
def foataWordsOfLen {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) :
    List (List (List (Fin N))) :=
  foataWordsAux I [] k

/-- Number of length-`k` elements in the Cartier–Foata trace monoid `M(Fin N, I)`. -/
def foataCount {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) : Nat :=
  (foataWordsOfLen I k).length

/-- Cumulative number of traces of length at most `D`. -/
def cumFoataCount {N : Nat} (I : Fin N → Fin N → Bool) : Nat → Nat
  | 0 => foataCount I 0
  | D + 1 => cumFoataCount I D + foataCount I (D + 1)

/-- Finite sum `∑_{i=0}^{n-1} f i` in `Int`. -/
def finSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n f + f n

/-- Cauchy product of formal power series over `Int`. -/
def fpsMulInt (f g : Nat → Int) (n : Nat) : Int :=
  finSumInt (n + 1) (fun i => f i * g (n - i))

/-- Multiplicative identity `1` in `Int[[t]]`. -/
def fpsOneInt (n : Nat) : Int :=
  if n = 0 then 1 else 0

/-- Right-to-left evaluation of a generator word on a state space `G`. -/
def evalWord {N : Nat} {G : Type} (gen : Fin N → G → G) : List (Fin N) → G → G
  | [], x => x
  | a :: w, x => evalWord gen w (gen a x)

/-- Generators respect the independence relation `I` if `I`-commuting generators commute. -/
def RespectsIndep {N : Nat} {G : Type} (I : Fin N → Fin N → Bool)
    (gen : Fin N → G → G) : Prop :=
  ∀ u v : Fin N, I u v = true → ∀ x : G, gen u (gen v x) = gen v (gen u x)

/-- Tile coordinates `(latitude, longitude)` of the Globe `A/B` ("Masterball") puzzle. -/
abbrev GlobeTile (A B : Nat) : Type :=
  Fin (A + 1) × Fin (2 * B)

/-- `n`-fold iteration of an endomorphism `f : α → α`. -/
def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterFun f n (f x)

/-- Latitude rotation `r_k` shifting row `k` by `+1 (mod 2B)`. -/
def globeRot (A B : Nat) (hB : 0 < B) (k : Fin (A + 1)) (p : GlobeTile A B) : GlobeTile A B :=
  if p.1 = k then (p.1, ⟨(p.2.val + 1) % (2 * B), Nat.mod_lt _ (by omega)⟩) else p

/-- Half-globe flip `f_m` inverting the hemisphere `{m, m+1, …, m+B-1} (mod 2B)`. -/
def globeFlip (A B : Nat) (hB : 0 < B) (m : Fin (2 * B)) (p : GlobeTile A B) : GlobeTile A B :=
  let offset := (p.2.val + 2 * B - m.val) % (2 * B)
  if offset < B then
    let newLat : Fin (A + 1) := ⟨A - p.1.val, by omega⟩
    let newLon : Fin (2 * B) := ⟨(m.val + (B - 1 - offset)) % (2 * B), Nat.mod_lt _ (by omega)⟩
    (newLat, newLon)
  else
    p

/-- Combined generator family `{r_0, …, r_A, f_0, …, f_{2B-1}}` of Globe `A/B`. -/
def globeGen (A B : Nat) (hB : 0 < B) (idx : Fin ((A + 1) + 2 * B)) :
    GlobeTile A B → GlobeTile A B :=
  if h : idx.val < A + 1 then
    globeRot A B hB ⟨idx.val, h⟩
  else
    globeFlip A B hB ⟨idx.val - (A + 1), by omega⟩

/-- Rotation-commutation independence graph on the Globe `A/B` generators (`K_{A+1} ⊔ E_{2B}`). -/
def globeRotIndep (A B : Nat) (u v : Fin ((A + 1) + 2 * B)) : Bool :=
  decide (u.val ≠ v.val ∧ u.val < A + 1 ∧ v.val < A + 1)

/-- Full Globe `A/B` independence graph (`K_{A+1} ⊔ B · K_2`), adding opposite-hemisphere flips. -/
def globeFullIndep (A B : Nat) (u v : Fin ((A + 1) + 2 * B)) : Bool :=
  decide (u.val ≠ v.val ∧
    ((u.val < A + 1 ∧ v.val < A + 1) ∨
     (A + 1 ≤ u.val ∧ A + 1 ≤ v.val ∧
      ((u.val - (A + 1) + B) % (2 * B) = v.val - (A + 1)))))

/-- Standard binomial coefficient `C(n, k)`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Cartier–Foata row-commuting matrix condition: entries in distinct rows commute. -/
def IsRowCommuting {n : Nat} {R : Type} [Ring R] (M : Fin n → Fin n → R) : Prop :=
  ∀ i j k l : Fin n, i ≠ j → M i k * M j l = M j l * M i k

/-- Manin matrix condition over an arbitrary (possibly non-commutative) ring `R`:
entries in the same column commute and cross-commutators of `2 × 2` minors match. -/
def IsManinMatrix {n : Nat} {R : Type} [Ring R] (M : Fin n → Fin n → R) : Prop :=
  (∀ i j k : Fin n, M i k * M j k = M j k * M i k) ∧
  (∀ i j k l : Fin n, M i k * M j l - M j l * M i k = M j k * M i l - M i l * M j k)

/-- Column determinant `M₀₀ M₁₁ - M₁₀ M₀₁` of a `2 × 2` matrix over a ring `R`. -/
def colDet2 {R : Type} [Ring R] (M : Fin 2 → Fin 2 → R) : R :=
  M 0 0 * M 1 1 - M 1 0 * M 0 1

/-- Classical adjugate matrix `[[M₁₁, -M₀₁], [-M₁₀, M₀₀]]` of a `2 × 2` matrix. -/
def adj2 {R : Type} [Ring R] (M : Fin 2 → Fin 2 → R) (i j : Fin 2) : R :=
  match i.val, j.val with
  | 0, 0 => M 1 1
  | 0, 1 => -M 0 1
  | 1, 0 => -M 1 0
  | _, _ => M 0 0

/-- Matrix product of `2 × 2` matrices over a ring `R`. -/
def matMul2 {R : Type} [Ring R] (A B : Fin 2 → Fin 2 → R) (i j : Fin 2) : R :=
  A i 0 * B 0 j + A i 1 * B 1 j

/--
**Main Theorem (MathOverflow 462618 — Cartier–Foata Enumeration, Masterball / Globe A/B Groups,
and Manin Matrices)**:

1. **Cartier–Foata Normal Form & Exact Generating Function**: For every finite symmetric
   irreflexive independence relation `I` on `Fin N`:
   - `foataWordsOfLen I k` is a duplicate-free complete enumeration of all valid length-`k`
     Foata normal forms, and `Quot.mk _ ∘ List.flatten` induces a bijection between
     `{ws ∈ foataWordsOfLen I k}` and `{t : Trace I | traceLen t = k}`;
   - the clique polynomial `μ_I(t)` and the trace-count series `F_I(t) = ∑_k foataCount I k · t^k`
     satisfy the exact Cartier–Foata identity `μ_I(t) · F_I(t) = 1` in `ℤ[[t]]`.
2. **Cartier–Foata Cayley-Graph Diameter Lower Bound**: For any state space `G` with generators
   `gen : Fin N → G → G` respecting `I`, word evaluation factors through `Trace I`, and any
   duplicate-free list `L : List G` of elements reachable from `x₀` in at most `D` steps satisfies
   `L.length ≤ cumFoataCount I D`.
3. **Masterball / Globe `A/B` Permutation Group & Clique Polynomials**: For all `A : Nat` and
   `B ≥ 1`:
   - each `globeRot A B hB k` is a bijection of exact order `2 B`, and all `r_k` pairwise commute;
   - each `globeFlip A B hB m` is an involution (non-trivial whenever `1 ≤ A ∨ 2 ≤ B`), and
     opposite-hemisphere flips `f_m`, `f_{(m+B) mod 2B}` commute;
   - `globeGen A B hB` respects both `globeRotIndep A B` and `globeFullIndep A B`, whose exact
     clique polynomials are `(1 - t)^{A+1} - 2 B t` and `(1 - t)^{A+1} - 2 B t + B t^2`.
4. **Manin Matrices Strictly Generalize Cartier–Foata Matrices**:
   - every Cartier–Foata row-commuting matrix over any ring `R` is a Manin matrix;
   - there exists a ring `R` and a `2 × 2` Manin matrix over `R` that is not row-commuting;
   - every `2 × 2` Manin matrix `M` satisfies `colDet2 M = M 1 1 * M 0 0 - M 0 1 * M 1 0` and
     the non-commutative Cramer identity `matMul2 (adj2 M) M i j = if i = j then colDet2 M else 0`.
-/
theorem main :
    -- Part 1: Cartier–Foata normal form bijection & exact identity μ_I(t) · F_I(t) = 1
    (∀ (N : Nat) (I : Fin N → Fin N → Bool), IsIndep I →
      (∀ k : Nat,
        (foataWordsOfLen I k).Nodup ∧
        (∀ ws : List (List (Fin N)),
          ws ∈ foataWordsOfLen I k ↔ IsFoataWord I ws ∧ ws.flatten.length = k) ∧
        (∀ t : Trace I, traceLen t = k →
          ∃ ws ∈ foataWordsOfLen I k, Quot.mk (TraceStep I) ws.flatten = t) ∧
        (∀ ws₁ ∈ foataWordsOfLen I k, ∀ ws₂ ∈ foataWordsOfLen I k,
          Quot.mk (TraceStep I) ws₁.flatten = Quot.mk (TraceStep I) ws₂.flatten → ws₁ = ws₂)) ∧
      fpsMulInt (cliquePoly I) (fun k => (foataCount I k : Int)) = fpsOneInt) ∧
    -- Part 2: Cartier–Foata Cayley-graph diameter / ball volume lower bound
    (∀ (N : Nat) (I : Fin N → Fin N → Bool) (G : Type) (gen : Fin N → G → G),
      IsIndep I → RespectsIndep I gen →
      (∀ w₁ w₂ : List (Fin N),
        Quot.mk (TraceStep I) w₁ = Quot.mk (TraceStep I) w₂ →
        ∀ x : G, evalWord gen w₁ x = evalWord gen w₂ x) ∧
      (∀ (x₀ : G) (D : Nat) (L : List G),
        L.Nodup →
        (∀ y ∈ L, ∃ w : List (Fin N), w.length ≤ D ∧ evalWord gen w x₀ = y) →
        L.length ≤ cumFoataCount I D)) ∧
    -- Part 3: Masterball / Globe A/B permutation group & exact clique polynomials
    (∀ (A B : Nat) (hB : 0 < B),
      (∀ k : Fin (A + 1),
        (∀ p, iterFun (globeRot A B hB k) (2 * B) p = p) ∧
        (∀ t : Nat, 0 < t → t < 2 * B → ∃ p, iterFun (globeRot A B hB k) t p ≠ p)) ∧
      (∀ k l : Fin (A + 1), ∀ p,
        globeRot A B hB k (globeRot A B hB l p) = globeRot A B hB l (globeRot A B hB k p)) ∧
      (∀ m : Fin (2 * B),
        (∀ p, globeFlip A B hB m (globeFlip A B hB m p) = p) ∧
        ((1 ≤ A ∨ 2 ≤ B) → ∃ p, globeFlip A B hB m p ≠ p) ∧
        (∀ p,
          let m' : Fin (2 * B) := ⟨(m.val + B) % (2 * B), Nat.mod_lt _ (by omega)⟩
          globeFlip A B hB m (globeFlip A B hB m' p) =
            globeFlip A B hB m' (globeFlip A B hB m p))) ∧
      IsIndep (globeRotIndep A B) ∧
      IsIndep (globeFullIndep A B) ∧
      RespectsIndep (globeRotIndep A B) (globeGen A B hB) ∧
      RespectsIndep (globeFullIndep A B) (globeGen A B hB) ∧
      (∀ n : Nat,
        cliquePoly (globeRotIndep A B) n =
          (if n % 2 = 0 then (natChoose (A + 1) n : Int) else -(natChoose (A + 1) n : Int)) -
          (if n = 1 then (2 * B : Int) else 0)) ∧
      (∀ n : Nat,
        cliquePoly (globeFullIndep A B) n =
          (if n % 2 = 0 then (natChoose (A + 1) n : Int) else -(natChoose (A + 1) n : Int)) -
          (if n = 1 then (2 * B : Int) else 0) +
          (if n = 2 then (B : Int) else 0))) ∧
    -- Part 4: Manin matrices strictly generalize Cartier–Foata row-commuting matrices & Cramer rule
    ((∀ (n : Nat) (R : Type) [Ring R] (M : Fin n → Fin n → R),
        IsRowCommuting M → IsManinMatrix M) ∧
     (∃ (R : Type) (_ : Ring R) (M : Fin 2 → Fin 2 → R),
        IsManinMatrix M ∧ ¬ IsRowCommuting M) ∧
     (∀ (R : Type) [Ring R] (M : Fin 2 → Fin 2 → R),
        IsManinMatrix M →
        colDet2 M = M 1 1 * M 0 0 - M 0 1 * M 1 0 ∧
        ∀ i j : Fin 2, matMul2 (adj2 M) M i j = if i = j then colDet2 M else 0)) := by
  sorry

end OMA.S_mo_462618
