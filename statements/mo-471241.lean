import Mathlib.Algebra.Ring.Defs

/-!
# Action of an algebraic group `G` on a scheme `X` with fixed rational point (MO 471241)

In M. Brion (Prop. 3.1.6) and J. Milne (Prop. 8.9), if an algebraic `k`-group
`G` acts faithfully on an irreducible locally Noetherian `k`-scheme `X` fixing
a `k`-rational point `x ∈ X(k)`, then `G` acts on the Artinian quotients
`𝒪_{X,x} / 𝔪_x^n` and embeds faithfully into `GL_k(𝒪_{X,x} / 𝔪_x^N)` for
`N ≫ 0`, hence `G` is affine. MO 471241 asks why the fixed point is assumed
`k`-rational rather than a closed `L`-point (`[L : k] < ∞`) or the generic
point `η`.

We formalize all four pillars of the exact mathematical answer:
1. **Brion–Milne infinitesimal-neighborhood faithfulness**:
   For any group `G` acting by ring automorphisms on a commutative ring `A`
   preserving a descending ideal filtration `(M_n)` (representing `𝔪_x^n`):
   - `G` acts by ring automorphisms `ρ_n` on every quotient `A / M_n`;
   - the kernels `K_n = ker(ρ_n)` form a descending chain of normal subgroups;
   - under Krull's intersection property `⋂_n M_n = {0}`, `⋂_n K_n = ker(act)`;
   - under Noetherian stabilization `K_m = K_N (m ≥ N)` and faithfulness of
     `act`, `ρ_N : G → Aut(A / M_N)` is injective.
2. **Closed non-rational `L`-point subtlety (`Gal(k[i]/k) = ℤ/2`)**:
   On `L = k[i] = k[t]/(t² + 1)` (for any commutative ring `k` with `2 ≠ 0`),
   conjugation `(a, b) ↦ (a, -b)` is a non-trivial `k`-algebra automorphism of
   order `2` fixing `0` (and hence fixing the maximal ideal `(t² + 1)`) while
   moving the `L`-point `i ↦ -i ≠ i`.
3. **Finite-dimensionality over `k` still holds for closed `L`-points (`[L : k] < ∞`)**:
   If a `k`-module filtration `M_0 ⊇ M_1 ⊇ ⋯ ⊇ M_n = {0}` has each successive
   quotient `M_j / M_{j+1}` spanned over `k` by a finite list of size `d_j`,
   then `M_0` is spanned over `k` by a finite list of size `∑_{j < n} d_j`
   (in particular, `d · ∑ r_j` when `[L : k] = d` and each graded piece has
   `L`-span of size `r_j`).
4. **Generic-point pathology (`𝔪_η = (0)` and infinite dimension of `k[t]`)**:
   The zero ideal `𝔪_η = (0)` is preserved by *every* ring automorphism and
   satisfies Krull's intersection trivially, yet over any nontrivial ring `k`
   (`1 ≠ 0`), no finite list of bounded-degree polynomials in `k[t]` spans
   `k[t]` over `k` (explicitly, `t^{D+1}` escapes the `k`-span).
-/

namespace OMA.S_mo_471241

/-- A group `G` acting by ring automorphisms on a commutative ring `A`. -/
structure RingAction (G A : Type) [Group G] [CommRing A] where
  act : G → A → A
  act_one : ∀ a, act 1 a = a
  act_mul : ∀ g h a, act (g * h) a = act g (act h a)
  act_zero : ∀ g, act g 0 = 0
  act_add : ∀ g a b, act g (a + b) = act g a + act g b
  act_neg : ∀ g a, act g (-a) = -(act g a)
  act_smul : ∀ g a b, act g (a * b) = act g a * act g b

/-- An ideal of a commutative ring `A`. -/
structure RingIdeal (A : Type) [CommRing A] where
  mem : A → Prop
  zero_mem : mem 0
  add_mem : ∀ {x y}, mem x → mem y → mem (x + y)
  neg_mem : ∀ {x}, mem x → mem (-x)
  mul_mem : ∀ (r : A) {x}, mem x → mem (r * x)

/-- Congruence modulo an ideal `I`: `x - y ∈ I`. -/
def idealRel {A : Type} [CommRing A] (I : RingIdeal A) (x y : A) : Prop :=
  I.mem (x - y)

/-- Quotient ring `A / I`. -/
def RingQuot {A : Type} [CommRing A] (I : RingIdeal A) : Type :=
  Quot (idealRel I)

/-- Canonical quotient projection `A → A / I`. -/
def toQuot {A : Type} [CommRing A] (I : RingIdeal A) (a : A) : RingQuot I :=
  Quot.mk (idealRel I) a

/-- A `G`-invariant descending filtration of ideals `M_0 ⊇ M_1 ⊇ ⋯` in `A`. -/
structure InvIdealFiltration {G A : Type} [Group G] [CommRing A] (α : RingAction G A) where
  ideal : Nat → RingIdeal A
  antitone : ∀ n a, (ideal (n + 1)).mem a → (ideal n).mem a
  invariant : ∀ n g a, (ideal n).mem a → (ideal n).mem (α.act g a)

/-- Induced `G`-action `ρ_n : G → (A / M_n → A / M_n)` on the `n`-th
infinitesimal neighborhood `Spec(A / M_n)`. -/
def infAction {G A : Type} [Group G] [CommRing A] {α : RingAction G A}
    (F : InvIdealFiltration α) (n : Nat) (g : G) :
    RingQuot (F.ideal n) → RingQuot (F.ideal n) :=
  Quot.lift (fun a => toQuot (F.ideal n) (α.act g a)) (fun x y h => by
    apply Quot.sound
    dsimp only [idealRel] at h ⊢
    have hsub : α.act g x - α.act g y = α.act g (x - y) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, α.act_neg]
    rw [hsub]
    exact F.invariant n g (x - y) h)

/-- Kernel `K_n = ker(ρ_n)` of the `G`-action on `A / M_n`. -/
def infKer {G A : Type} [Group G] [CommRing A] {α : RingAction G A}
    (F : InvIdealFiltration α) (n : Nat) (g : G) : Prop :=
  ∀ a : A, (F.ideal n).mem (α.act g a - a)

/-- Quadratic extension `k[i] = k[t]/(t² + 1)` represented as pairs `(a, b)`. -/
abbrev QuadExt (k : Type) : Type := k × k

/-- Multiplication in `k[i]`: `(a + b i)(c + d i) = (a c - b d) + (a d + b c) i`. -/
def quadMul {k : Type} [CommRing k] (z w : QuadExt k) : QuadExt k :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Addition in `k[i]`. -/
def quadAdd {k : Type} [CommRing k] (z w : QuadExt k) : QuadExt k :=
  (z.1 + w.1, z.2 + w.2)

/-- Galois conjugation `(a, b) ↦ (a, -b)` on `k[i]`. -/
def quadConj {k : Type} [CommRing k] (z : QuadExt k) : QuadExt k :=
  (z.1, -z.2)

/-- `k`-linear combination of a list of elements in a commutative ring `A`
(acting as a `k`-module via a scalar map `smul : k → A → A`). -/
def linComb {k A : Type} [CommRing A] (smul : k → A → A) : List (k × A) → A
  | [] => 0
  | (c, v) :: rest => smul c v + linComb smul rest

/-- Membership in the `k`-span of a finite list `B : List A`:
every element of the linear combination uses only generators from `B`. -/
def inSpan {k A : Type} [CommRing A] (smul : k → A → A) (B : List A) (x : A) : Prop :=
  ∃ cs : List (k × A), (∀ p ∈ cs, p.2 ∈ B) ∧ linComb smul cs = x

/-- Zero ideal `(0)` of a commutative ring `A` (corresponding to the generic point `η`). -/
def zeroIdeal (A : Type) [CommRing A] : RingIdeal A where
  mem := fun a => a = 0
  zero_mem := rfl
  add_mem := fun hx hy => by rw [hx, hy, add_zero]
  neg_mem := fun hx => by
    rw [hx]
    calc -(0 : A) = -0 + 0 := (add_zero _).symm
      _ = 0 := neg_add_cancel 0
  mul_mem := fun _ {_} hx => by rw [hx, mul_zero]

/-- A polynomial in `k[t]` given by a coefficient function `Nat → k` and a degree bound `deg`. -/
structure BoundedPoly (k : Type) [CommRing k] where
  coeff : Nat → k
  deg : Nat
  vanish : ∀ d, deg < d → coeff d = 0

/-- Monomial `t^D` in `k[t]`. -/
def monomial {k : Type} [CommRing k] (D : Nat) : Nat → k :=
  fun d => if d = D then 1 else 0

/-- `k`-linear combination of polynomials `Nat → k`, evaluated at degree `d`. -/
def polyLinComb {k : Type} [CommRing k] : List (k × (Nat → k)) → Nat → k
  | [], _ => 0
  | (c, p) :: rest, d => c * p d + polyLinComb rest d

/-- Complete formalization of MO 471241 (*Action of an algebraic group `G` on a
scheme `X` with fixed rational point*):
1. Brion–Milne infinitesimal-neighborhood faithfulness: `ρ_n` is a group action
   on `A / M_n`, `infKer` is a descending chain of normal subgroups, Krull's
   intersection `⋂ M_n = 0` yields `⋂ K_n = ker(act)`, and stabilization plus
   faithfulness makes `ρ_N : G → Aut(A / M_N)` injective.
2. Non-rational closed `L`-point subtlety: conjugation on `k[i]` is a
   `k`-algebra automorphism of order `2` fixing `0` yet moving `i ↦ -i ≠ i`
   whenever `2 ≠ 0`.
3. Finite spanning bound for filtered `k`-modules: if a descending filtration
   `V_0 ⊇ V_1 ⊇ ⋯ ⊇ V_n = {0}` has successive quotients spanned by finite lists
   of sizes `d_j`, then `V_0` is spanned by a finite list of size `∑ d_j`.
4. Generic-point pathology: `𝔪_η = (0)` is preserved by every ring automorphism,
   yet `k[t]` is not finitely spanned over any nontrivial ring `k` (`1 ≠ 0`). -/
theorem main :
    -- Part 1: Brion–Milne infinitesimal-neighborhood faithfulness
    (∀ (G A : Type) [Group G] [CommRing A] (α : RingAction G A) (F : InvIdealFiltration α),
      -- (1a) ρ_n is a genuine group action on A / M_n
      (∀ n q, infAction F n 1 q = q) ∧
      (∀ n g h q, infAction F n (g * h) q = infAction F n g (infAction F n h q)) ∧
      -- (1b) infKer is a descending chain of normal subgroups
      (∀ n g, infKer F (n + 1) g → infKer F n g) ∧
      (∀ n, infKer F n 1) ∧
      (∀ n g h, infKer F n g → infKer F n h → infKer F n (g * h)) ∧
      (∀ n g, infKer F n g → infKer F n g⁻¹) ∧
      (∀ n g h, infKer F n h → infKer F n (g * h * g⁻¹)) ∧
      -- (1c) Krull intersection ⇒ ⋂ K_n = ker(act)
      ((∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        ∀ g : G, (∀ n, infKer F n g) ↔ (∀ a : A, α.act g a = a)) ∧
      -- (1d) Krull intersection + stabilization + faithfulness ⇒ ρ_N injective
      ((∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        (∀ g : G, (∀ a : A, α.act g a = a) → g = 1) →
        ∀ N : Nat, (∀ m, N ≤ m → ∀ g, infKer F N g → infKer F m g) →
        ∀ g₁ g₂ : G, (∀ q : RingQuot (F.ideal N), infAction F N g₁ q = infAction F N g₂ q) →
          g₁ = g₂)) ∧
    -- Part 2: Non-rational closed L-point subtlety on k[i]
    (∀ (k : Type) [CommRing k],
      (∀ z : QuadExt k, quadConj (quadConj z) = z) ∧
      (∀ z w : QuadExt k, quadConj (quadAdd z w) = quadAdd (quadConj z) (quadConj w)) ∧
      (∀ z w : QuadExt k, quadConj (quadMul z w) = quadMul (quadConj z) (quadConj w)) ∧
      (quadConj ((0 : k), (0 : k)) = (0, 0)) ∧
      ((2 : k) ≠ 0 → quadConj ((0 : k), (1 : k)) ≠ (0, 1))) ∧
    -- Part 3: Finite-spanning extension lemma for filtered k-modules (closed L-points)
    (∀ (k A : Type) [CommRing A] (smul : k → A → A)
       (n : Nat) (V : Nat → A → Prop) (B : Nat → List A),
      (∀ j a, V (j + 1) a → V j a) →
      (∀ a, V n a → a = 0) →
      (∀ j a, V j a → ∃ b, inSpan smul (B j) b ∧ V (j + 1) (a - b)) →
      ∃ Btot : List A,
        (∀ a, V 0 a → inSpan smul Btot a) ∧
        Btot.length = (List.range n).foldl (fun acc j => acc + (B j).length) 0) ∧
    -- Part 4: Generic-point pathology (𝔪_η = (0) fixed by all auts, yet k[t] infinite-dimensional)
    ((∀ (G A : Type) [Group G] [CommRing A] (α : RingAction G A) (g : G) (a : A),
        (zeroIdeal A).mem a → (zeroIdeal A).mem (α.act g a)) ∧
      (∀ (k : Type) [CommRing k], (1 : k) ≠ 0 →
        ∀ (B : List (BoundedPoly k)),
          ∃ D : Nat, ∀ cs : List (k × (Nat → k)),
            (∀ p ∈ cs, ∃ q ∈ B, p.2 = q.coeff) →
            polyLinComb cs D ≠ monomial D D)) := by
  sorry

end OMA.S_mo_471241
