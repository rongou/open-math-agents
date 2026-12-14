import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.S_mo_309940

/-!
# Sharpness of the 1/6-constant in the Cancellation Theorem (MathOverflow 309940)

We formalize the sharpness question for the small-cancellation asphericity threshold:
given a group presentation `⟨S | R⟩` with freely and cyclically reduced relators containing
no proper powers, minimum relator length (girth) `Λ`, and every piece `x` (common suffix
of two distinct cyclic conjugates of `R ∪ R⁻¹`) satisfying `|x| ≤ c · Λ`, is `c = 1/6`
sharp for asphericity of the presentation complex `P(S, R)`?

The answer is **no** — the sharp threshold for asphericity is `c = 1/5`, not `1/6`:

1. **Every `c = p / q < 1/5` implies the combinatorial `C(6)` condition**: If `5 p < q`
   and every piece `x` satisfies `q · |x| ≤ p · Λ`, then `5 · |x| < |r|` for every
   `r ∈ R`, so no relator `r ∈ R` can be factored as a concatenation of fewer than `6`
   pieces.
2. **Euler's formula / combinatorial Gauss–Bonnet obstruction**: Every finite reduced
   spherical diagram (`V - E + F = 2`, vertex degrees `≥ 3`, `∑_{f ∈ F} deg(f) = 2 E`)
   satisfies `∑_{f ∈ F} (6 - deg(f)) ≥ 12`, forcing at least one face of degree `≤ 5`.
   Thus `C(6)` forbids reduced spherical diagrams, so every constant `c < 1/5` still forces
   diagrammatic asphericity.
3. **Exact sharpness at `c = 1/5` via the dodecahedron presentation**: The 30-generator,
   12-relator presentation from the pentagonal faces of the dodecahedron has uniform girth
   `Λ = 5`, freely and cyclically reduced relators with no proper powers, maximum piece
   length exactly `1 = (1/5) · Λ`, a nontrivial cellular 2-cycle `∑_{i} f_i ∈ ker(∂₂)`
   (so `H₂(P; ℤ) ≠ 0`), closed 5-cycle boundary loops killing all relators under any vertex
   coboundary map, and realizes the exact spherical Euler equality `20 - 30 + 12 = 2`.
-/

/-- Formal inverse of a signed generator `(s, b)`. -/
def invLetter {S : Type*} (l : S × Bool) : S × Bool :=
  (l.1, !l.2)

/-- Formal inverse of a signed word. -/
def invWord {S : Type*} (w : List (S × Bool)) : List (S × Bool) :=
  w.reverse.map invLetter

/-- Cyclic shift of a list by `k` positions. -/
def cyclicShift {α : Type*} (w : List α) (k : ℕ) : List α :=
  w.drop (k % w.length) ++ w.take (k % w.length)

/-- A signed word is freely reduced if no adjacent letters are formal inverses. -/
def IsFreelyReduced {S : Type*} (w : List (S × Bool)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), w[i] ≠ invLetter w[i + 1]

/-- A signed word is cyclically reduced if it is freely reduced and its last and first
letters are not formal inverses. -/
def IsCyclicallyReduced {S : Type*} (w : List (S × Bool)) : Prop :=
  IsFreelyReduced w ∧ ∀ (h : 0 < w.length), w[w.length - 1] ≠ invLetter w[0]

/-- A word is a proper power if it is the `k`-fold concatenation of some word with `k ≥ 2`. -/
def IsProperPower {α : Type*} (w : List α) : Prop :=
  ∃ (u : List α) (k : ℕ), 2 ≤ k ∧ w = (List.replicate k u).flatten

/-- The symmetrized closure of a relator list `R`: all cyclic shifts of elements of `R`
and their formal inverses. -/
def symmetrized {S : Type*} (R : List (List (S × Bool))) : List (List (S × Bool)) :=
  (R ++ R.map invWord).flatMap (fun r => (List.range r.length).map (cyclicShift r))

/-- A word `x` is a piece of `R` if it is a common suffix of two distinct words `w₁ ≠ w₂`
in the symmetrized closure of `R` (matching `yx` and `zx` in MO 309940). -/
def IsPiece {S : Type*} (R : List (List (S × Bool))) (x : List (S × Bool)) : Prop :=
  ∃ (w₁ w₂ : List (S × Bool)),
    w₁ ∈ symmetrized R ∧ w₂ ∈ symmetrized R ∧ w₁ ≠ w₂ ∧ x <:+ w₁ ∧ x <:+ w₂

/-- The 30 oriented edges `(src, dst)` of the dodecahedron on `Fin 20` vertices. -/
def dodecaEdges : List (Fin 20 × Fin 20) :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9),
   (5, 10), (5, 14), (6, 10), (6, 11), (7, 11), (7, 12), (8, 12), (8, 13), (9, 13), (9, 14),
   (10, 15), (11, 16), (12, 17), (13, 18), (14, 19), (15, 16), (15, 19), (16, 17), (17, 18),
   (18, 19)]

/-- The 12 coherently oriented pentagonal face-boundary relators of the dodecahedron
on `Fin 30` edge generators. -/
def dodecaRelators : List (List (Fin 30 × Bool)) :=
  [[(0, true), (3, true), (5, true), (7, true), (1, false)],
   [(0, false), (2, true), (10, true), (12, false), (4, false)],
   [(3, false), (4, true), (13, true), (14, false), (6, false)],
   [(5, false), (6, true), (15, true), (16, false), (8, false)],
   [(7, false), (8, true), (17, true), (18, false), (9, false)],
   [(1, true), (9, true), (19, true), (11, false), (2, false)],
   [(12, true), (20, true), (25, true), (21, false), (13, false)],
   [(14, true), (21, true), (27, true), (22, false), (15, false)],
   [(16, true), (22, true), (28, true), (23, false), (17, false)],
   [(18, true), (23, true), (29, true), (24, false), (19, false)],
   [(11, true), (24, true), (26, false), (20, false), (10, false)],
   [(26, true), (29, false), (28, false), (27, false), (25, false)]]

/-- Signed exponent sum of generator `e` in a signed word `w`. -/
def signedCount {S : Type*} [DecidableEq S] (e : S) (w : List (S × Bool)) : ℤ :=
  (w.map (fun l => if l.1 = e then (if l.2 then (1 : ℤ) else -1) else 0)).sum

/-- Cellular boundary map `∂₂ : C₂(P) → C₁(P)` of a presentation complex with relators `R`. -/
def cellularBoundary₂ {S : Type*} [DecidableEq S]
    (R : List (List (S × Bool))) (c : Fin R.length → ℤ) (e : S) : ℤ :=
  ((List.finRange R.length).map (fun i => c i * signedCount e (R.get i))).sum

/-- Oriented endpoint pair `(start, finish)` of a signed edge `(e, b)` of the dodecahedron. -/
def directedEndpoints (l : Fin 30 × Bool) : Fin 20 × Fin 20 :=
  let ep := dodecaEdges.get ⟨l.1.val, by simp [dodecaEdges, l.1.isLt]⟩
  if l.2 then ep else (ep.2, ep.1)

/-- A signed edge word forms a closed directed cycle in the dodecahedron 1-skeleton. -/
def IsClosedDodecaCycle (w : List (Fin 30 × Bool)) : Prop :=
  0 < w.length ∧
  ∀ (i : ℕ) (hi : i < w.length),
    (directedEndpoints w[i]).2 =
      (directedEndpoints (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega)))).1

theorem main :
    (∀ (S : Type) (R : List (List (S × Bool))) (Λ p q : ℕ),
      0 < Λ → 0 < q → 5 * p < q →
      (∀ r ∈ R, Λ ≤ r.length) →
      (∀ x : List (S × Bool), IsPiece R x → q * x.length ≤ p * Λ) →
      (∀ r ∈ R, ∀ x : List (S × Bool), IsPiece R x → 5 * x.length < r.length) ∧
      (∀ r ∈ R, ∀ ps : List (List (S × Bool)),
        (∀ x ∈ ps, IsPiece R x) → ps.flatten = r → 6 ≤ ps.length)) ∧
    (∀ (ι : Type) (F : Finset ι) (V E : ℕ) (deg : ι → ℕ),
      (V : ℤ) - (E : ℤ) + (F.card : ℤ) = 2 →
      3 * V ≤ 2 * E →
      ∑ f ∈ F, deg f = 2 * E →
      (12 : ℤ) ≤ ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) ∧
      ∃ f ∈ F, deg f ≤ 5) ∧
    (dodecaRelators.length = 12 ∧
      (∀ r ∈ dodecaRelators, r.length = 5 ∧ IsCyclicallyReduced r ∧ ¬ IsProperPower r) ∧
      (∀ x : List (Fin 30 × Bool), IsPiece dodecaRelators x → 5 * x.length ≤ 5) ∧
      (∃ x : List (Fin 30 × Bool), IsPiece dodecaRelators x ∧ x.length = 1) ∧
      (cellularBoundary₂ dodecaRelators (fun _ => 1) = fun _ => 0) ∧
      (∀ r ∈ dodecaRelators, IsClosedDodecaCycle r)) := by
  sorry

end OMA.S_mo_309940
