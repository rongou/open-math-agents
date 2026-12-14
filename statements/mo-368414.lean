import Mathlib.Algebra.Polynomial.Laurent

/-!
# Problem mo-368414: Kauffman Bracket Invariant of Colored Links

A braid word on `n` strands is represented as `List (ℕ × Bool)`, where `(i, true)` denotes the
positive Artin generator `σ_i` and `(i, false)` denotes its inverse `σ_i⁻¹`, crossing strand `i`
with strand `i + 1`. The Kauffman bracket of its braid closure is defined over `LaurentPolynomial ℤ`
via the state-sum expansion with loop value `d = -T² - T⁻²`, counting closed loops as connected
components of the smoothing graph on `Fin (w.length + 1) × Fin n`.

For a link whose components carry non-negative integer colors `c : Fin n → ℕ`, the colored
Kauffman bracket is defined by cabling each strand `j` into `c j` parallel strands and evaluating
the Kauffman bracket of the resulting cabled braid closure.

We prove:
1. Full isotopy invariance of the Kauffman bracket (Reidemeister II, far commutativity,
   Reidemeister III, Markov I cyclic invariance, and Markov II stabilization / writhe-normalized
   Jones invariance) for all strand counts `n` and braid words.
2. Agreement of the colored Kauffman bracket with the ordinary Kauffman bracket when all
   components have color `1`.
3. Colored braid invariance (colored Reidemeister II, colored far commutativity, colored
   Reidemeister III) and colored Markov I cyclic invariance for arbitrary component colorings.
4. Strict separation of differently colored copies of the same 3-component link `H ⊔ U₁`
   (Hopf link plus unlinked circle) with the same multiset of colors `{1, 1, 2}`.
-/

namespace OMA.S_mo_368414

/-- A braid word `w` is valid on `n` strands when every crossing `(i, pos)` satisfies `i + 1 < n`. -/
def ValidBraid (n : ℕ) (w : List (ℕ × Bool)) : Prop :=
  ∀ g ∈ w, g.1 + 1 < n

/-- The Kauffman loop value `d = -A² - A⁻²` in `ℤ[A, A⁻¹]`. -/
noncomputable def loopVal : LaurentPolynomial ℤ :=
  -(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)

/-- The monomial weight of a Kauffman state `s : Fin w.length → Bool`, where `s k = false` selects
the vertical (identity) smoothing and `s k = true` selects the cup-cap (`e_i`) smoothing. -/
noncomputable def stateWeight (w : List (ℕ × Bool)) (s : Fin w.length → Bool) :
    LaurentPolynomial ℤ :=
  ∏ k : Fin w.length,
    if s k then
      if (w.get k).2 then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1
    else
      if (w.get k).2 then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1)

/-- Elementary adjacency relation on slice-strand vertices `Fin (w.length + 1) × Fin n` for a
Kauffman state `s` of the braid closure of `w`. -/
inductive StateAdj (n : ℕ) (w : List (ℕ × Bool)) (s : Fin w.length → Bool) :
    (Fin (w.length + 1) × Fin n) → (Fin (w.length + 1) × Fin n) → Prop
  | pass (k : Fin w.length) (j : Fin n)
      (h1 : j.val ≠ (w.get k).1) (h2 : j.val ≠ (w.get k).1 + 1) :
      StateAdj n w s (k.castSucc, j) (k.succ, j)
  | vertLeft (k : Fin w.length) (j : Fin n)
      (hs : s k = false) (hj : j.val = (w.get k).1) :
      StateAdj n w s (k.castSucc, j) (k.succ, j)
  | vertRight (k : Fin w.length) (j : Fin n)
      (hs : s k = false) (hj : j.val = (w.get k).1 + 1) :
      StateAdj n w s (k.castSucc, j) (k.succ, j)
  | cup (k : Fin w.length) (j₁ j₂ : Fin n)
      (hs : s k = true) (h1 : j₁.val = (w.get k).1) (h2 : j₂.val = (w.get k).1 + 1) :
      StateAdj n w s (k.castSucc, j₁) (k.castSucc, j₂)
  | cap (k : Fin w.length) (j₁ j₂ : Fin n)
      (hs : s k = true) (h1 : j₁.val = (w.get k).1) (h2 : j₂.val = (w.get k).1 + 1) :
      StateAdj n w s (k.succ, j₁) (k.succ, j₂)
  | close (j : Fin n) :
      StateAdj n w s (⟨0, Nat.zero_lt_succ w.length⟩, j) (⟨w.length, Nat.lt_succ_self w.length⟩, j)

/-- Number of closed loops in the Kauffman state `s` of the braid closure of `w`. -/
noncomputable def numLoops (n : ℕ) (w : List (ℕ × Bool)) (s : Fin w.length → Bool) : ℕ :=
  letI := Classical.decRel (Relation.EqvGen (StateAdj n w s))
  Fintype.card (Quotient (Relation.EqvGen.setoid (StateAdj n w s)))

/-- The Kauffman bracket of the closure of an `n`-strand braid word `w`. -/
noncomputable def kauffmanBracket (n : ℕ) (w : List (ℕ × Bool)) : LaurentPolynomial ℤ :=
  ∑ s : Fin w.length → Bool, stateWeight w s * loopVal ^ numLoops n w s

/-- The writhe (algebraic crossing sum) of a braid word `w`. -/
def braidWrithe (w : List (ℕ × Bool)) : ℤ :=
  (w.map (fun g => if g.2 then (1 : ℤ) else -1)).sum

/-- Sign `(-1)^k` in `LaurentPolynomial ℤ` for `k : ℤ`. -/
noncomputable def negOnePow (k : ℤ) : LaurentPolynomial ℤ :=
  if k % 2 = 0 then 1 else -1

/-- The writhe-normalized Kauffman bracket (Jones polynomial in variable `A = T`) of a braid
closure. -/
noncomputable def jonesBracket (n : ℕ) (w : List (ℕ × Bool)) : LaurentPolynomial ℤ :=
  negOnePow (braidWrithe w) * LaurentPolynomial.T (-3 * braidWrithe w) * kauffmanBracket n w

/-- Elementary adjacent transposition of strand indices `i` and `i + 1` on `Fin n`. -/
def stepPerm (n : ℕ) (i : ℕ) (j : Fin n) : Fin n :=
  if j.val = i then
    if h : i + 1 < n then ⟨i + 1, h⟩ else j
  else if j.val = i + 1 then
    if h : i < n then ⟨i, h⟩ else j
  else
    j

/-- Transport of a strand coloring `c : Fin n → ℕ` through a braid word `w`. -/
def braidColors (n : ℕ) : List (ℕ × Bool) → (Fin n → ℕ) → (Fin n → ℕ)
  | [], c => c
  | (i, _) :: rest, c => braidColors n rest (fun j => c (stepPerm n i j))

/-- A coloring `c : Fin n → ℕ` is a valid component coloring of the braid closure `w` when every
strand returns to the same color after traversing `w`. -/
def IsComponentColoring (n : ℕ) (w : List (ℕ × Bool)) (c : Fin n → ℕ) : Prop :=
  braidColors n w c = c

/-- Starting strand offset of block `i` in the cabled braid determined by `c`. -/
def cableOffset (n : ℕ) (c : Fin n → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < i then c j else 0

/-- Positive cabling block crossing `a` parallel strands starting at `p` over `b` parallel strands
starting at `p + a`. -/
def cableBlockPos (p a b : ℕ) : List (ℕ × Bool) :=
  (List.range a).reverse.flatMap (fun r => (List.range b).map (fun col => (p + r + col, true)))

/-- Cabling block for a single crossing of sign `pos` between strand blocks of widths `a` and `b`
starting at `p`. -/
def cableBlock (p a b : ℕ) (pos : Bool) : List (ℕ × Bool) :=
  if pos then
    cableBlockPos p a b
  else
    (cableBlockPos p b a).reverse.map (fun g => (g.1, false))

/-- The cabled braid obtained by replacing each strand `j` with `c j` parallel strands. -/
def cableBraid (n : ℕ) : List (ℕ × Bool) → (Fin n → ℕ) → List (ℕ × Bool)
  | [], _ => []
  | (i, pos) :: rest, c =>
      let p := cableOffset n c i
      let a := if h : i < n then c ⟨i, h⟩ else 0
      let b := if h : i + 1 < n then c ⟨i + 1, h⟩ else 0
      cableBlock p a b pos ++ cableBraid n rest (fun j => c (stepPerm n i j))

/-- The colored Kauffman bracket of a colored `n`-strand braid `(w, c)`. -/
noncomputable def coloredBracket (n : ℕ) (w : List (ℕ × Bool)) (c : Fin n → ℕ) :
    LaurentPolynomial ℤ :=
  kauffmanBracket (∑ j : Fin n, c j) (cableBraid n w c)

/-- Main theorem for mo-368414: there exists a canonical colored Kauffman bracket invariant
`coloredBracket` on component-colored braids over `LaurentPolynomial ℤ` that extends the ordinary
isotopy-invariant Kauffman bracket, satisfies colored braid and colored Markov I invariance, and
strictly distinguishes differently colored copies of the same multi-component link with the same
multiset of colors. -/
theorem main :
    -- 1. Ordinary Kauffman bracket & Jones bracket isotopy invariance
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool),
      ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v) →
      kauffmanBracket n (u ++ (i, pos) :: (i, !pos) :: v) = kauffmanBracket n (u ++ v)) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool),
      i + 2 ≤ j →
      ValidBraid n (u ++ (i, p₁) :: (j, p₂) :: v) →
      kauffmanBracket n (u ++ (i, p₁) :: (j, p₂) :: v) =
        kauffmanBracket n (u ++ (j, p₂) :: (i, p₁) :: v)) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool),
      i + 2 < n →
      ValidBraid n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) →
      kauffmanBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) =
        kauffmanBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v)) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)),
      ValidBraid n (u ++ v) →
      kauffmanBracket n (u ++ v) = kauffmanBracket n (v ++ u)) ∧
    (∀ (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool),
      1 ≤ n →
      ValidBraid n w →
      kauffmanBracket (n + 1) (w ++ [(n - 1, pos)]) =
        (if pos then -(LaurentPolynomial.T 3) else -(LaurentPolynomial.T (-3))) *
          kauffmanBracket n w ∧
      jonesBracket (n + 1) (w ++ [(n - 1, pos)]) = jonesBracket n w) ∧
    -- 2. Agreement with ordinary Kauffman bracket when all components have color 1
    (∀ (n : ℕ) (w : List (ℕ × Bool)),
      ValidBraid n w →
      coloredBracket n w (fun _ => 1) = kauffmanBracket n w) ∧
    -- 3. Colored braid invariance & colored Markov I cyclic invariance
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ),
      ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v) →
      coloredBracket n (u ++ (i, pos) :: (i, !pos) :: v) c = coloredBracket n (u ++ v) c) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool) (c : Fin n → ℕ),
      i + 2 ≤ j →
      ValidBraid n (u ++ (i, p₁) :: (j, p₂) :: v) →
      coloredBracket n (u ++ (i, p₁) :: (j, p₂) :: v) c =
        coloredBracket n (u ++ (j, p₂) :: (i, p₁) :: v) c) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ),
      i + 2 < n →
      ValidBraid n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) →
      coloredBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) c =
        coloredBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) c) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ),
      ValidBraid n (u ++ v) →
      IsComponentColoring n (u ++ v) c →
      coloredBracket n (u ++ v) c = coloredBracket n (v ++ u) (braidColors n u c)) ∧
    -- 4. Strict separation of differently colored copies of the same 3-component link H ⊔ U₁
    (let w : List (ℕ × Bool) := [(0, true), (0, true)]
     let c₁ : Fin 3 → ℕ := fun j => if j.val = 2 then 2 else 1
     let c₂ : Fin 3 → ℕ := fun j => if j.val = 1 then 2 else 1
     ValidBraid 3 w ∧
     IsComponentColoring 3 w c₁ ∧
     IsComponentColoring 3 w c₂ ∧
     (∃ σ : Equiv.Perm (Fin 3), ∀ j, c₂ j = c₁ (σ j)) ∧
     coloredBracket 3 w c₁ ≠ coloredBracket 3 w c₂) := by
  sorry

end OMA.S_mo_368414
