import Mathlib.Tactic.Ring

/-!
# Base Change of a Ruled Surface (MO 491587)

Formalization of Hartshorne's invariant `e = -deg(E_0)` for geometrically ruled
surfaces `X = P(E) → C` (Hartshorne Prop. V.2.8) and its behavior under base
change `X ×_C B ≅ P(f* E) → B` along a finite morphism `f : B → C` of degree
`d = deg(f) ≥ 1`:
1. Uniqueness of the invariant `e`, twist invariance, and maximal destabilizing
   subbundle characterization.
2. General base-change formula `e(X ×_C B) = d * e + 2 * k ≥ d * e` (with
   `k = -deg(M) ≥ 0`), mod-2 parity conservation, and exact equality criterion.
3. Decomposable rank-2 bundles, Hirzebruch surfaces `F_e = P(O ⊕ O(-e))` over
   `P^1`, and exact formula `e(F_e ×_{P^1} B) = deg(f) * e` (in particular `2 * e`
   for any degree-2 branched cover `f : E → P^1` from an elliptic curve).
4. Numerical intersection ring `Num(X) = ℤ·C_0 ⊕ ℤ·F` with the projection formula
   under `f̃*(C_0) = C'_0 + k·F'`, plus an explicit witness of strict jump
   `e(X ×_C B) > deg(f) * e(X)` when `f* E_0` fails to stay normalized.
-/

namespace OMA.S_mo_491587

/-- Picard group of a smooth projective curve with degree homomorphism and
nonzero global-section predicate `HasSec L` (`H^0(C, L) ≠ 0`). -/
structure CurvePic where
  Pic : Type
  zero : Pic
  add : Pic → Pic → Pic
  neg : Pic → Pic
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  deg : Pic → ℤ
  deg_zero : deg zero = 0
  deg_add : ∀ a b, deg (add a b) = deg a + deg b
  deg_neg : ∀ a, deg (neg a) = -deg a
  HasSec : Pic → Prop
  hasSec_zero : HasSec zero
  deg_nonneg_of_hasSec : ∀ L, HasSec L → 0 ≤ deg L
  hasSec_add : ∀ L₁ L₂, HasSec L₁ → HasSec L₂ → HasSec (add L₁ L₂)

/-- Finite dominant morphism `f : B → C` of degree `d ≥ 1` between smooth
projective curves, acting by pullback `f* : Pic(C) → Pic(B)`. -/
structure CurveMorphism (C B : CurvePic) where
  degMap : ℕ
  degMap_pos : 0 < degMap
  pull : C.Pic → B.Pic
  pull_zero : pull C.zero = B.zero
  pull_add : ∀ L₁ L₂, pull (C.add L₁ L₂) = B.add (pull L₁) (pull L₂)
  pull_neg : ∀ L, pull (C.neg L) = B.neg (pull L)
  deg_pull : ∀ L, B.deg (pull L) = (degMap : ℤ) * C.deg L
  hasSec_pull : ∀ L, C.HasSec L → B.HasSec (pull L)

/-- A rank-2 vector bundle `E` on `C` recorded by its determinant `det(E) ∈ Pic(C)`
and its twisted global-section predicate `HasTwistSec L` (`H^0(C, E ⊗ L) ≠ 0`). -/
structure Rank2Bundle (C : CurvePic) where
  det : C.Pic
  HasTwistSec : C.Pic → Prop

/-- Degree of a rank-2 vector bundle `deg(E) = deg(det(E))`. -/
def bundleDeg {C : CurvePic} (E : Rank2Bundle C) : ℤ :=
  C.deg E.det

/-- Twisting a rank-2 vector bundle `E` by a line bundle `N ∈ Pic(C)`:
`det(E ⊗ N) = det(E) ⊗ N^{⊗ 2}` and `H^0((E ⊗ N) ⊗ L) = H^0(E ⊗ (N ⊗ L))`. -/
def twist {C : CurvePic} (E : Rank2Bundle C) (N : C.Pic) : Rank2Bundle C where
  det := C.add E.det (C.add N N)
  HasTwistSec := fun L => E.HasTwistSec (C.add N L)

/-- Hartshorne's normalization condition (Prop. V.2.8):
`H^0(C, E_0) ≠ 0`, and `H^0(C, E_0 ⊗ L) = 0` for all `L ∈ Pic(C)` with `deg(L) < 0`. -/
def IsNormalized {C : CurvePic} (E : Rank2Bundle C) : Prop :=
  E.HasTwistSec C.zero ∧ ∀ L : C.Pic, C.deg L < 0 → ¬ E.HasTwistSec L

/-- Hartshorne invariant `e(E_0) = -deg(E_0)` of a normalized rank-2 bundle. -/
def hartshorneInv {C : CurvePic} (E₀ : Rank2Bundle C) : ℤ :=
  -bundleDeg E₀

/-- Compatibility of a pullback rank-2 bundle `E_B` on `B` with `f : B → C`
and `E_C` on `C`: `det(f* E_C) = f*(det E_C)` and pullback preserves nonzero
twisted sections. -/
def IsPullbackBundle {C B : CurvePic} (f : CurveMorphism C B)
    (E_C : Rank2Bundle C) (E_B : Rank2Bundle B) : Prop :=
  E_B.det = f.pull E_C.det ∧
  ∀ L : C.Pic, E_C.HasTwistSec L → E_B.HasTwistSec (f.pull L)

/-- Concrete decomposable rank-2 vector bundle `L₁ ⊕ L₂` on `C`, with
`det = L₁ ⊗ L₂` and `H^0((L₁ ⊕ L₂) ⊗ M) ≠ 0 ↔ H^0(L₁ ⊗ M) ≠ 0 ∨ H^0(L₂ ⊗ M) ≠ 0`. -/
def decompBundle {C : CurvePic} (L₁ L₂ : C.Pic) : Rank2Bundle C where
  det := C.add L₁ L₂
  HasTwistSec := fun M => C.HasSec (C.add L₁ M) ∨ C.HasSec (C.add L₂ M)

/-- Concrete Picard data of the projective line `P^1`: `Pic(P^1) = ℤ`,
`deg(n) = n`, `H^0(P^1, O(n)) ≠ 0 ↔ 0 ≤ n`. -/
def projLinePic : CurvePic where
  Pic := ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  deg := fun n => n
  deg_zero := rfl
  deg_add := fun _ _ => rfl
  deg_neg := fun _ => rfl
  HasSec := fun n => 0 ≤ n
  hasSec_zero := le_refl 0
  deg_nonneg_of_hasSec := fun _ h => h
  hasSec_add := fun _ _ h₁ h₂ => Int.add_nonneg h₁ h₂

/-- Line bundle `O_{P^1}(n)` in `Pic(P^1)`. -/
def projLineO (n : ℤ) : projLinePic.Pic := n

/-- Normalized rank-2 bundle `O_{P^1} ⊕ O_{P^1}(-e)` of the Hirzebruch surface `F_e`. -/
def hirzebruchBundle (e : ℤ) : Rank2Bundle projLinePic :=
  decompBundle (projLineO 0) (projLineO (-e))

/-- Numerical equivalence class `a·C_0 + b·F ∈ Num(X) = ℤ·C_0 ⊕ ℤ·F` on a
ruled surface with invariant `e`. -/
def numInter (e : ℤ) (D₁ D₂ : ℤ × ℤ) : ℤ :=
  -e * D₁.1 * D₂.1 + D₁.1 * D₂.2 + D₁.2 * D₂.1

/-- Pullback `f̃* : Num(X) → Num(X ×_C B)` along a degree-`d` base change with
normalization jump `k ≥ 0`: `f̃*(C_0) = C'_0 + k·F'`, `f̃*(F) = d·F'`. -/
def numPull (d k : ℤ) (D : ℤ × ℤ) : ℤ × ℤ :=
  (D.1, k * D.1 + d * D.2)

/-- Part 1 (Hartshorne Prop. V.2.8): Uniqueness of the invariant `e = -deg(E_0)`
across all normalized twists of `E`, invariance under twisting `E ↦ E ⊗ N`, and
characterization `e = max { 2·deg(L) - deg(E) | H^0(E ⊗ L⁻¹) ≠ 0 }`. -/
def Part1 : Prop :=
  ∀ (C : CurvePic) (E : Rank2Bundle C),
    (∀ N₁ N₂ : C.Pic,
      IsNormalized (twist E N₁) → IsNormalized (twist E N₂) →
      C.deg N₁ = C.deg N₂ ∧
      hartshorneInv (twist E N₁) = hartshorneInv (twist E N₂)) ∧
    (∀ N M : C.Pic,
      IsNormalized (twist E N) →
      ∃ N' : C.Pic,
        IsNormalized (twist (twist E M) N') ∧
        hartshorneInv (twist (twist E M) N') = hartshorneInv (twist E N)) ∧
    (∀ N : C.Pic, IsNormalized (twist E N) →
      hartshorneInv (twist E N) = 2 * C.deg (C.neg N) - bundleDeg E ∧
      ∀ L : C.Pic, E.HasTwistSec (C.neg L) →
        2 * C.deg L - bundleDeg E ≤ hartshorneInv (twist E N))

/-- Part 2 (General Base Change Theorem): For any degree-`d` morphism `f : B → C`,
normalized `E_0` on `C` with invariant `e`, and pullback `E_B` on `B`:
`E_B` has a nonzero global section, and any normalization `E'_0 = E_B ⊗ M` satisfies
`deg(M) ≤ 0`, `e(E'_0) = d·e + 2·(-deg M) ≥ d·e`, `2 ∣ (e(E'_0) - d·e)`, and
`e(E'_0) = d·e ↔ IsNormalized E_B`. -/
def Part2 : Prop :=
  ∀ (C B : CurvePic) (f : CurveMorphism C B)
    (E₀ : Rank2Bundle C) (E_B : Rank2Bundle B),
    IsNormalized E₀ → IsPullbackBundle f E₀ E_B →
    E_B.HasTwistSec B.zero ∧
    ∀ M : B.Pic, IsNormalized (twist E_B M) →
      B.deg M ≤ 0 ∧
      hartshorneInv (twist E_B M) =
        (f.degMap : ℤ) * hartshorneInv E₀ + 2 * (-B.deg M) ∧
      (f.degMap : ℤ) * hartshorneInv E₀ ≤ hartshorneInv (twist E_B M) ∧
      2 ∣ (hartshorneInv (twist E_B M) - (f.degMap : ℤ) * hartshorneInv E₀) ∧
      (hartshorneInv (twist E_B M) = (f.degMap : ℤ) * hartshorneInv E₀ ↔
        IsNormalized E_B)

/-- Part 3 (Decomposable Bundles, Hirzebruch Surfaces, and Elliptic Double Cover):
Every decomposable bundle `L₁ ⊕ L₂` has a normalized twist with invariant
`|deg L₁ - deg L₂|`; its pullback along any degree-`d` morphism `f : B → C`
remains normalized with invariant `d · |deg L₁ - deg L₂|`; in particular, for any
`e ≥ 0` and any `f : B → P^1` of degree `d`, the base change of `F_e` has invariant
`d · e` (and `2 · e` for a degree-2 cover `f : E → P^1`). -/
def Part3 : Prop :=
  (∀ (C : CurvePic) (L₁ L₂ : C.Pic),
    ∃ N : C.Pic,
      IsNormalized (twist (decompBundle L₁ L₂) N) ∧
      hartshorneInv (twist (decompBundle L₁ L₂) N) =
        |C.deg L₁ - C.deg L₂|) ∧
  (∀ (C B : CurvePic) (f : CurveMorphism C B) (L₁ L₂ : C.Pic),
    C.deg L₂ ≤ C.deg L₁ →
    let E₀ := twist (decompBundle L₁ L₂) (C.neg L₁)
    let E_B := decompBundle (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁)))
    IsNormalized E₀ ∧
    IsPullbackBundle f E₀ E_B ∧
    IsNormalized E_B ∧
    hartshorneInv E_B = (f.degMap : ℤ) * hartshorneInv E₀) ∧
  (∀ (B : CurvePic) (f : CurveMorphism projLinePic B) (e : ℤ),
    0 ≤ e →
    let E_B := decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e)))
    IsNormalized (hirzebruchBundle e) ∧
    hartshorneInv (hirzebruchBundle e) = e ∧
    IsPullbackBundle f (hirzebruchBundle e) E_B ∧
    IsNormalized E_B ∧
    hartshorneInv E_B = (f.degMap : ℤ) * e ∧
    (f.degMap = 2 → hartshorneInv E_B = 2 * e))

/-- Part 4 (Numerical Intersection Theory & Strict Jump Phenomenon):
(a) In `Num(X) = ℤ·C_0 ⊕ ℤ·F`, `C_0^2 = -e`, `C_0·F = 1`, `F^2 = 0`, and under
`e' = d·e + 2·k` the pullback `f̃*(C_0) = C'_0 + k·F'`, `f̃*(F) = d·F'` satisfies
the exact projection formula `f̃*(D₁)·f̃*(D₂) = d·(D₁·D₂)`.
(b) There exists a degree-2 morphism `f : B → C`, a normalized bundle `E_0` on `C`
with `e(E_0) = -1`, and a compatible pullback `E_B` on `B` that is NOT normalized
and whose normalization has strictly larger invariant `e(E'_0) = 0 > -2 = d·e(E_0)`. -/
def Part4 : Prop :=
  (∀ (e d k : ℤ) (D₁ D₂ : ℤ × ℤ),
    numInter e (1, 0) (1, 0) = -e ∧
    numInter e (1, 0) (0, 1) = 1 ∧
    numInter e (0, 1) (0, 1) = 0 ∧
    numInter (d * e + 2 * k) (numPull d k D₁) (numPull d k D₂) =
      d * numInter e D₁ D₂) ∧
  (∃ (C B : CurvePic) (f : CurveMorphism C B)
     (E₀ : Rank2Bundle C) (E_B : Rank2Bundle B) (M : B.Pic),
    f.degMap = 2 ∧
    IsNormalized E₀ ∧
    hartshorneInv E₀ = -1 ∧
    IsPullbackBundle f E₀ E_B ∧
    ¬ IsNormalized E_B ∧
    IsNormalized (twist E_B M) ∧
    hartshorneInv (twist E_B M) = 0 ∧
    (f.degMap : ℤ) * hartshorneInv E₀ < hartshorneInv (twist E_B M))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_491587
