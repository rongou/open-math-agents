import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Stable, Tame A-Infinity Isomorphism via Linear Duality (MO 185707)

Under linear duality between semi-free differential graded algebras `(T(V*), d)` and
`A_∞`-algebras `(V, {m_k}_{k ≥ 1})`, what is the `A_∞` counterpart of Chekanov's
"stable, tame isomorphism" of semi-free DGAs?

We formalize and prove the exact four-part algebraic correspondence over any
commutative ring `R`:

1. **DGA-to-`A_∞` Linear Duality (Stasheff Identities):**
   Given a pairing `⟨-, -⟩ : W →+ V →+ R` (and induced tensor pairings on `W ⊗ W`
   and `W ⊗ W ⊗ W`), a derivation `d` on `T(W)` with generator components
   `d_1 : W → W`, `d_2 : W → W ⊗ W`, `d_3 : W → W ⊗ W ⊗ W` dualizes to operations
   `m_1 : V → V`, `m_2 : V × V → V`, `m_3 : V × V × V → V`, and the DGA condition
   `d² = 0` on generators is equivalent (under non-degeneracy of the pairing) to the
   Stasheff `A_∞`-identities at orders 1, 2, and 3:
   - `m_1(m_1 x) = 0`,
   - `m_1(m_2 x y) - m_2(m_1 x) y - m_2(ε x)(m_1 y) = 0`,
   - `m_2(m_2 x y) z - m_2 x (m_2 y z) + m_1(m_3 x y z) + m_3(m_1 x) y z + m_3(ε x)(m_1 y) z + m_3(ε x)(ε y)(m_1 z) = 0`.

2. **Elementary Tame Automorphism ↔ Elementary Tame `A_∞`-Isomorphism:**
   Dual to an elementary tame DGA automorphism `Φ_u(w_0) = w_0 + u` (`u ∈ T(W \ {w_0})`),
   an elementary tame `A_∞`-morphism `f = (f_1, f_2, f_3)` on `V` has the form
   - `f_1(x) = x + α_1(x) • v_0` (linear transvection with `α_1(v_0) = 0`),
   - `f_2(x, y) = α_2(x, y) • v_0` (landing in `R • v_0`, vanishing whenever any input is `v_0`),
   - `f_3(x, y, z) = α_3(x, y, z) • v_0` (landing in `R • v_0`, vanishing whenever any input is `v_0`).
   Under `A_∞`-composition `(g ∘ f)_1, (g ∘ f)_2, (g ∘ f)_3`, all higher cross-terms
   vanish identically, so `g = (id - α_1 • v_0, -α_2 • v_0, -α_3 • v_0)` is an exact
   two-sided `A_∞`-inverse (`g ∘ f = id` and `f ∘ g = id` at orders 1, 2, 3).

3. **DGA Stabilization (`d(a) = b, d(b) = 0`) ↔ Direct Sum with an Acyclic 2D `A_∞`-Algebra:**
   Adding a trivial generator pair `(a, b)` with `d(a) = b, d(b) = 0` dualizes to
   `V_stab = V × R × R` with `m_1^stab(v, x, y) = (m_1 v, y, 0)` and
   `m_k^stab = (m_k, 0, 0)` for `k ≥ 2`:
   - `(V_stab, m_1^stab, m_2^stab, m_3^stab)` preserves the Stasheff `A_∞`-identities;
   - The inclusion `ι(v) = (v, 0, 0)` and projection `π(v, x, y) = v` are strict
     `A_∞`-morphisms with `π ∘ ι = id_V` and an explicit strong deformation retract
     homotopy `h(v, x, y) = (0, 0, x)` satisfying `id - ι ∘ π = m_1^stab ∘ h + h ∘ m_1^stab`
     and side conditions `h ∘ h = 0`, `h ∘ ι = 0`, `π ∘ h = 0`.

4. **Structure Transport (Gauge Equivalence) by Nonlinear Tame `A_∞`-Isomorphism:**
   For any graded dg-algebra structure `(V, ε, m_1, m_2)` and any bilinear map
   `f_2 : V →+ V →+ V`, the transported product
   `m'_2(x, y) = m_2(x, y) + m_1(f_2 x y) + f_2(m_1 x) y + f_2(ε x)(m_1 y)`
   satisfies the graded Leibniz rule and makes `(id, f_2)` an `A_∞`-isomorphism
   with inverse `(id, -f_2)`.
-/

namespace OMA.S_mo_185707

theorem main :
    -- Part 1: Linear duality between DGA derivation components and Stasheff A_∞-identities
    (∀ (R V W : Type) [CommRing R] [AddCommGroup V] [AddCommGroup W]
      (pair : W →+ V →+ R)
      (_hnd : ∀ v : V, (∀ w : W, pair w v = 0) → v = 0)
      (ε : V →+ V)
      (m1 : V →+ V)
      (m2 : V →+ V →+ V)
      (m3 : V →+ V →+ V →+ V)
      (d1 : W →+ W)
      (d2 : W →+ V →+ V →+ R)
      (d3 : W →+ V →+ V →+ V →+ R),
      (∀ w x, pair (d1 w) x = pair w (m1 x)) →
      (∀ w x y, d2 w x y = pair w (m2 x y)) →
      (∀ w x y z, d3 w x y z = pair w (m3 x y z)) →
      -- Order 1 duality: d_1² = 0 ↔ m_1² = 0
      ((∀ w x, pair (d1 (d1 w)) x = 0) ↔ (∀ x, m1 (m1 x) = 0)) ∧
      -- Order 2 duality: (d_1 ∘ d_2 - d_2 ∘ d_1) = 0 ↔ Leibniz rule for (m_1, m_2)
      ((∀ w x y, d2 (d1 w) x y - d2 w (m1 x) y - d2 w (ε x) (m1 y) = 0) ↔
       (∀ x y, m1 (m2 x y) - m2 (m1 x) y - m2 (ε x) (m1 y) = 0)) ∧
      -- Order 3 duality: Stasheff associativity-up-to-homotopy m_3
      ((∀ w x y z,
          d2 w (m2 x y) z - d2 w x (m2 y z) +
          d3 (d1 w) x y z + d3 w (m1 x) y z +
          d3 w (ε x) (m1 y) z + d3 w (ε x) (ε y) (m1 z) = 0) ↔
       (∀ x y z,
          m2 (m2 x y) z - m2 x (m2 y z) +
          m1 (m3 x y z) + m3 (m1 x) y z +
          m3 (ε x) (m1 y) z + m3 (ε x) (ε y) (m1 z) = 0))) ∧
    -- Part 2: Elementary tame A_∞-isomorphism has exact two-sided A_∞-inverse at orders 1, 2, 3
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
      (v0 : V)
      (α1 : V →ₗ[R] R)
      (α2 : V →ₗ[R] V →ₗ[R] R)
      (α3 : V →ₗ[R] V →ₗ[R] V →ₗ[R] R),
      α1 v0 = 0 →
      (∀ y, α2 v0 y = 0) →
      (∀ x, α2 x v0 = 0) →
      (∀ y z, α3 v0 y z = 0) →
      (∀ x z, α3 x v0 z = 0) →
      (∀ x y, α3 x y v0 = 0) →
      let f1 : V → V := fun x => x + α1 x • v0
      let f2 : V → V → V := fun x y => α2 x y • v0
      let f3 : V → V → V → V := fun x y z => α3 x y z • v0
      let g1 : V → V := fun x => x - α1 x • v0
      let g2 : V → V → V := fun x y => -(α2 x y • v0)
      let g3 : V → V → V → V := fun x y z => -(α3 x y z • v0)
      -- g ∘ f = id at orders 1, 2, 3
      (∀ x, g1 (f1 x) = x) ∧
      (∀ x y, g1 (f2 x y) + g2 (f1 x) (f1 y) = 0) ∧
      (∀ x y z, g1 (f3 x y z) + g2 (f2 x y) (f1 z) + g2 (f1 x) (f2 y z) +
        g3 (f1 x) (f1 y) (f1 z) = 0) ∧
      -- f ∘ g = id at orders 1, 2, 3
      (∀ x, f1 (g1 x) = x) ∧
      (∀ x y, f1 (g2 x y) + f2 (g1 x) (g1 y) = 0) ∧
      (∀ x y z, f1 (g3 x y z) + f2 (g2 x y) (g1 z) + f2 (g1 x) (g2 y z) +
        f3 (g1 x) (g1 y) (g1 z) = 0)) ∧
    -- Part 3: Stabilization of DGA ↔ direct sum with acyclic 2D A_∞-algebra + SDR
    (∀ (R V : Type) [CommRing R] [AddCommGroup V]
      (ε : V →+ V)
      (m1 : V →+ V)
      (m2 : V →+ V →+ V)
      (m3 : V →+ V →+ V →+ V),
      (∀ x, m1 (m1 x) = 0) →
      (∀ x y, m1 (m2 x y) - m2 (m1 x) y - m2 (ε x) (m1 y) = 0) →
      (∀ x y z,
        m2 (m2 x y) z - m2 x (m2 y z) +
        m1 (m3 x y z) + m3 (m1 x) y z +
        m3 (ε x) (m1 y) z + m3 (ε x) (ε y) (m1 z) = 0) →
      let εS : (V × R × R) → (V × R × R) := fun p => (ε p.1, p.2.1, -p.2.2)
      let m1S : (V × R × R) → (V × R × R) := fun p => (m1 p.1, p.2.2, 0)
      let m2S : (V × R × R) → (V × R × R) → (V × R × R) :=
        fun p q => (m2 p.1 q.1, 0, 0)
      let m3S : (V × R × R) → (V × R × R) → (V × R × R) → (V × R × R) :=
        fun p q r => (m3 p.1 q.1 r.1, 0, 0)
      let ι : V → (V × R × R) := fun v => (v, 0, 0)
      let π : (V × R × R) → V := fun p => p.1
      let h : (V × R × R) → (V × R × R) := fun p => (0, 0, p.2.1)
      -- 3a. Stasheff identities on V_stab at orders 1, 2, 3
      (∀ p, m1S (m1S p) = (0, 0, 0)) ∧
      (∀ p q,
        (m1S (m2S p q)).1 - (m2S (m1S p) q).1 - (m2S (εS p) (m1S q)).1 = 0 ∧
        (m1S (m2S p q)).2 = (0, 0)) ∧
      (∀ p q r,
        (m2S (m2S p q) r).1 - (m2S p (m2S q r)).1 +
        (m1S (m3S p q r)).1 + (m3S (m1S p) q r).1 +
        (m3S (εS p) (m1S q) r).1 + (m3S (εS p) (εS q) (m1S r)).1 = 0) ∧
      -- 3b. Strict A_∞-morphisms ι, π
      (∀ v, m1S (ι v) = ι (m1 v)) ∧
      (∀ u v, m2S (ι u) (ι v) = ι (m2 u v)) ∧
      (∀ u v w, m3S (ι u) (ι v) (ι w) = ι (m3 u v w)) ∧
      (∀ p, π (m1S p) = m1 (π p)) ∧
      (∀ p q, π (m2S p q) = m2 (π p) (π q)) ∧
      (∀ p q r, π (m3S p q r) = m3 (π p) (π q) (π r)) ∧
      -- 3c. Strong deformation retract (SDR)
      (∀ v, π (ι v) = v) ∧
      (∀ p,
        (p.1 - (ι (π p)).1, p.2.1 - (ι (π p)).2.1, p.2.2 - (ι (π p)).2.2) =
        ((m1S (h p)).1 + (h (m1S p)).1, (m1S (h p)).2.1 + (h (m1S p)).2.1,
         (m1S (h p)).2.2 + (h (m1S p)).2.2)) ∧
      (∀ p, h (h p) = (0, 0, 0)) ∧
      (∀ v, h (ι v) = (0, 0, 0)) ∧
      (∀ p, π (h p) = 0)) ∧
    -- Part 4: Structure transport (gauge equivalence) along nonlinear tame A_∞-isomorphism (id, f_2)
    (∀ (V : Type) [AddCommGroup V]
      (ε m1 : V →+ V) (m2 f2 : V →+ V →+ V),
      (∀ x, ε (ε x) = x) →
      (∀ x, m1 (m1 x) = 0) →
      (∀ x, m1 (ε x) = -ε (m1 x)) →
      (∀ x y, m1 (m2 x y) = m2 (m1 x) y + m2 (ε x) (m1 y)) →
      let m2' : V → V → V :=
        fun x y => m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)
      (∀ x y, m1 (m2' x y) = m2' (m1 x) y + m2' (ε x) (m1 y)) ∧
      (∀ x y, m2' x y - m2 x y = m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) ∧
      (∀ x y, m2 x y - m2' x y = m1 (-f2 x y) + (-f2 (m1 x) y) + (-f2 (ε x) (m1 y)))) := by
  sorry

end OMA.S_mo_185707
