import Mathlib.Data.Int.Basic

/-!
# Filtration of a Vector Bundle on P^2 via the Beilinson Spectral Sequence (MO 509294)

This statement formalizes the affirmative answer to MO 509294 from the spectral
sequence formalism for a second-quadrant 3-column cohomological double complex
`K^{p, q}` supported in `p ∈ {-2, -1, 0}` and `q ∈ Nat` (such as a Čech or
injective resolution computing the Beilinson spectral sequence
`E_1^{p, q} = H^q(P^2, E(p)) ⊗ Omega^{-p}(-p)` for a vector bundle `E` on `P^2`):

1. **Column Filtration `0 = F^1 ⊆ F^0 ⊆ F^{-1} ⊆ F^{-2} = H^0(Tot(K))`**:
   The degree-0 total cohomology `H^0(Tot(K))` carries the canonical decreasing
   column filtration `F^1 ⊆ F^0 ⊆ F^{-1} ⊆ F^{-2}` with `F^1 = {0}` and
   `F^{-2} = H^0(Tot(K))`.

2. **Transgression Differential `d_2` and Exact Convergence (`E_3 = E_∞`)**:
   For every `q : Nat`, the transgression differential
   `d_2^{-2, q+1} : E_2^{-2, q+1} → E_2^{0, q}` (given by its graph `D2Graph K q`)
   is a well-defined total, functional, additive group homomorphism, and the
   spectral sequence degenerates at `E_3 = E_∞` with three canonical bijective
   homomorphisms:
   - `φ0 : E_∞^{0, 0} → F^0` sending `[x_0] ↦ [(0, 0, x_0)]` (so `E_∞^{0, 0} ≅ F^0/F^1 = F^0`),
   - `φm1 : F^{-1} / F^0 → E_2^{-1, 1} = E_∞^{-1, 1}` sending `[(0, x_{-1}, x_0)] ↦ [x_{-1}]`,
   - `φm2 : H^0(Tot(K)) / F^{-1} → ker(d_2^{-2, 2}) = E_∞^{-2, 2}` sending `[(x_{-2}, x_{-1}, x_0)] ↦ [x_{-2}]`.
   Moreover, the canonical projection `E_1^{0, 0} → E_2^{0, 0} → E_∞^{0, 0} ≅ F^0`
   is surjective (reflecting `H^0(P^2, E) ⊗ O ↠ F^0 ↪ E`).

3. **Beilinson Acyclicity Consequences (`H^{-1}(Tot) = H^1(Tot) = 0`)**:
   When `H^{-1}(Tot(K)) = 0` and `H^1(Tot(K)) = 0` (as in the Beilinson spectral
   sequence converging to `E` in degree `0`), `d_2^{-2, 1} : E_2^{-2, 1} → E_2^{0, 0}`
   is injective and `d_2^{-2, 2} : E_2^{-2, 2} → E_2^{0, 1}` is surjective.

4. **Concrete Strict 3-Step Example with Nontrivial `d_2`**:
   There exists an explicit second-quadrant 3-column double complex `K` over `Int`
   with `H^{-1}(Tot(K)) = 0` and `H^1(Tot(K)) = 0`, strict inclusions
   `0 = F^1 ⊊ F^0 ⊊ F^{-1} ⊊ F^{-2} = H^0(Tot(K))`, and a nonzero differential
   `d_2^{-2, 1}`.
-/

namespace OMA.S_mo_509294

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  A : Type
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x

/-- Group homomorphism between two `AbGroup`s. -/
structure AbHom (G H : AbGroup) where
  fn : G.A → H.A
  map_zero : fn G.zero = H.zero
  map_add : ∀ x y, fn (G.add x y) = H.add (fn x) (fn y)
  map_neg : ∀ x, fn (G.neg x) = H.neg (fn x)

/--
A second-quadrant 3-column cohomological double complex `K^{p, q}` supported in
columns `p ∈ {-2, -1, 0}` and rows `q : Nat`, with vertical differentials
`dv_p^q : K^{p, q} → K^{p, q+1}` and horizontal differentials
`dh_{-2}^q : K^{-2, q} → K^{-1, q}`, `dh_{-1}^q : K^{-1, q} → K^{0, q}`
satisfying `dv ∘ dv = 0`, `dh ∘ dh = 0`, and `dh ∘ dv + dv ∘ dh = 0`.
-/
structure DoubleComplex3 where
  obj_m2 : Nat → AbGroup
  obj_m1 : Nat → AbGroup
  obj_0 : Nat → AbGroup
  dv_m2 : ∀ q : Nat, AbHom (obj_m2 q) (obj_m2 (q + 1))
  dv_m1 : ∀ q : Nat, AbHom (obj_m1 q) (obj_m1 (q + 1))
  dv_0 : ∀ q : Nat, AbHom (obj_0 q) (obj_0 (q + 1))
  dh_m2 : ∀ q : Nat, AbHom (obj_m2 q) (obj_m1 q)
  dh_m1 : ∀ q : Nat, AbHom (obj_m1 q) (obj_0 q)
  dv_m2_sq : ∀ q x, (dv_m2 (q + 1)).fn ((dv_m2 q).fn x) = (obj_m2 (q + 2)).zero
  dv_m1_sq : ∀ q x, (dv_m1 (q + 1)).fn ((dv_m1 q).fn x) = (obj_m1 (q + 2)).zero
  dv_0_sq : ∀ q x, (dv_0 (q + 1)).fn ((dv_0 q).fn x) = (obj_0 (q + 2)).zero
  dh_sq : ∀ q x, (dh_m1 q).fn ((dh_m2 q).fn x) = (obj_0 q).zero
  anticomm_m2 : ∀ q x,
    (obj_m1 (q + 1)).add ((dh_m2 (q + 1)).fn ((dv_m2 q).fn x))
      ((dv_m1 q).fn ((dh_m2 q).fn x)) = (obj_m1 (q + 1)).zero
  anticomm_m1 : ∀ q x,
    (obj_0 (q + 1)).add ((dh_m1 (q + 1)).fn ((dv_m1 q).fn x))
      ((dv_0 q).fn ((dh_m1 q).fn x)) = (obj_0 (q + 1)).zero

/-- Cochain in `Tot^{-1}(K) = K^{-2, 1} ⊕ K^{-1, 0}` (since `K^{0, -1} = 0`). -/
structure TotM1 (K : DoubleComplex3) where
  x_m2 : (K.obj_m2 1).A
  x_m1 : (K.obj_m1 0).A

/-- Cochain in `Tot^n(K) = K^{-2, n+2} ⊕ K^{-1, n+1} ⊕ K^{0, n}` for `n : Nat`. -/
structure TotElem (K : DoubleComplex3) (n : Nat) where
  x_m2 : (K.obj_m2 (n + 2)).A
  x_m1 : (K.obj_m1 (n + 1)).A
  x_0 : (K.obj_0 n).A

/-- Addition in `Tot^n(K)`. -/
def totAdd {K : DoubleComplex3} {n : Nat} (u v : TotElem K n) : TotElem K n where
  x_m2 := (K.obj_m2 (n + 2)).add u.x_m2 v.x_m2
  x_m1 := (K.obj_m1 (n + 1)).add u.x_m1 v.x_m1
  x_0 := (K.obj_0 n).add u.x_0 v.x_0

/-- Negation in `Tot^n(K)`. -/
def totNeg {K : DoubleComplex3} {n : Nat} (u : TotElem K n) : TotElem K n where
  x_m2 := (K.obj_m2 (n + 2)).neg u.x_m2
  x_m1 := (K.obj_m1 (n + 1)).neg u.x_m1
  x_0 := (K.obj_0 n).neg u.x_0

/-- Zero element of `Tot^n(K)`. -/
def totZero (K : DoubleComplex3) (n : Nat) : TotElem K n where
  x_m2 := (K.obj_m2 (n + 2)).zero
  x_m1 := (K.obj_m1 (n + 1)).zero
  x_0 := (K.obj_0 n).zero

/-- Total differential `D^{-2} : K^{-2, 0} → Tot^{-1}(K)`. -/
def totDiffM2 (K : DoubleComplex3) (u : (K.obj_m2 0).A) : TotM1 K where
  x_m2 := (K.dv_m2 0).fn u
  x_m1 := (K.dh_m2 0).fn u

/-- Total differential `D^{-1} : Tot^{-1}(K) → Tot^0(K)`. -/
def totDiffM1 (K : DoubleComplex3) (u : TotM1 K) : TotElem K 0 where
  x_m2 := (K.dv_m2 1).fn u.x_m2
  x_m1 := (K.obj_m1 1).add ((K.dh_m2 1).fn u.x_m2) ((K.dv_m1 0).fn u.x_m1)
  x_0 := (K.dh_m1 0).fn u.x_m1

/-- Total differential `D^n : Tot^n(K) → Tot^{n+1}(K)` for `n : Nat`. -/
def totDiff (K : DoubleComplex3) (n : Nat) (u : TotElem K n) : TotElem K (n + 1) where
  x_m2 := (K.dv_m2 (n + 2)).fn u.x_m2
  x_m1 := (K.obj_m1 (n + 2)).add ((K.dh_m2 (n + 2)).fn u.x_m2) ((K.dv_m1 (n + 1)).fn u.x_m1)
  x_0 := (K.obj_0 (n + 1)).add ((K.dh_m1 (n + 1)).fn u.x_m1) ((K.dv_0 n).fn u.x_0)

/-- Acyclicity of `Tot(K)` in degree `-1`: `H^{-1}(Tot(K)) = 0`. -/
def IsAcyclicM1 (K : DoubleComplex3) : Prop :=
  ∀ u : TotM1 K, totDiffM1 K u = totZero K 0 → ∃ y : (K.obj_m2 0).A, totDiffM2 K y = u

/-- Acyclicity of `Tot(K)` in degree `1`: `H^1(Tot(K)) = 0`. -/
def IsAcyclic1 (K : DoubleComplex3) : Prop :=
  ∀ u : TotElem K 1, totDiff K 1 u = totZero K 2 → ∃ y : TotElem K 0, totDiff K 0 y = u

/-- Degree-0 total cocycles `Z^0(Tot(K))`. -/
abbrev Z0Tot (K : DoubleComplex3) := { u : TotElem K 0 // totDiff K 0 u = totZero K 1 }

/-- Coboundary equivalence relation on `Z^0(Tot(K))`. -/
def h0Rel (K : DoubleComplex3) (u v : Z0Tot K) : Prop :=
  ∃ y : TotM1 K, totDiffM1 K y = totAdd u.1 (totNeg v.1)

/-- Degree-0 total cohomology `H^0(Tot(K)) = Z^0(Tot(K)) / B^0(Tot(K))`. -/
def H0Tot (K : DoubleComplex3) : Type := Quot (h0Rel K)

/-- Canonical class `[u] ∈ H^0(Tot(K))`. -/
def h0Mk (K : DoubleComplex3) (u : Z0Tot K) : H0Tot K := Quot.mk (h0Rel K) u

/-- Zero class `0 ∈ H^0(Tot(K))`. -/
def h0Zero (K : DoubleComplex3) : H0Tot K :=
  h0Mk K ⟨totZero K 0, by
    unfold totDiff totZero
    simp only [AbHom.map_zero, AbGroup.add_zero]⟩

/-- Column filtration `F^1 = {0}` on `H^0(Tot(K))`. -/
def InF1 (K : DoubleComplex3) (c : H0Tot K) : Prop :=
  c = h0Zero K

/-- Column filtration `F^0`: classes represented in column `p ≥ 0` (`x_{-2} = 0, x_{-1} = 0`). -/
def InF0 (K : DoubleComplex3) (c : H0Tot K) : Prop :=
  ∃ u : Z0Tot K, c = h0Mk K u ∧
    u.1.x_m2 = (K.obj_m2 2).zero ∧ u.1.x_m1 = (K.obj_m1 1).zero

/-- Column filtration `F^{-1}`: classes represented in columns `p ≥ -1` (`x_{-2} = 0`). -/
def InFm1 (K : DoubleComplex3) (c : H0Tot K) : Prop :=
  ∃ u : Z0Tot K, c = h0Mk K u ∧ u.1.x_m2 = (K.obj_m2 2).zero

/-- Column filtration `F^{-2} = H^0(Tot(K))`. -/
def InFm2 (K : DoubleComplex3) (_c : H0Tot K) : Prop := True

/-- Degree-0 cocycles with `x_{-2} = 0` (representing `F^{-1}`). -/
abbrev Z0Fm1 (K : DoubleComplex3) := { u : Z0Tot K // u.1.x_m2 = (K.obj_m2 2).zero }

/-- Equivalence relation on `Z0Fm1 K` modulo `F^0`. -/
def fm1ModF0Rel (K : DoubleComplex3) (u v : Z0Fm1 K) : Prop :=
  ∃ (y : TotM1 K) (w0 : (K.obj_0 0).A),
    (K.dv_0 0).fn w0 = (K.obj_0 1).zero ∧
    totDiffM1 K y = totAdd (totAdd u.1.1 (totNeg v.1.1))
      ⟨(K.obj_m2 2).zero, (K.obj_m1 1).zero, (K.obj_0 0).neg w0⟩

/-- Carrier of `F^{-1} / F^0`. -/
def Fm1ModF0 (K : DoubleComplex3) : Type := Quot (fm1ModF0Rel K)

/-- Canonical projection `Z0Fm1 K → F^{-1} / F^0`. -/
def fm1ModF0Mk (K : DoubleComplex3) (u : Z0Fm1 K) : Fm1ModF0 K := Quot.mk (fm1ModF0Rel K) u

/-- Equivalence relation on `Z0Tot K` modulo `F^{-1}`. -/
def h0ModFm1Rel (K : DoubleComplex3) (u v : Z0Tot K) : Prop :=
  ∃ (y : TotM1 K) (w : Z0Fm1 K),
    totDiffM1 K y = totAdd (totAdd u.1 (totNeg v.1)) (totNeg w.1.1)

/-- Carrier of `F^{-2} / F^{-1} = H^0(Tot(K)) / F^{-1}`. -/
def H0ModFm1 (K : DoubleComplex3) : Type := Quot (h0ModFm1Rel K)

/-- Canonical projection `Z0Tot K → H^0(Tot(K)) / F^{-1}`. -/
def h0ModFm1Mk (K : DoubleComplex3) (u : Z0Tot K) : H0ModFm1 K := Quot.mk (h0ModFm1Rel K) u

/-- Vertical cocycles `ker(d_v^{0, q})` for `q : Nat`. -/
abbrev Zv0 (K : DoubleComplex3) (q : Nat) :=
  { x : (K.obj_0 q).A // (K.dv_0 q).fn x = (K.obj_0 (q + 1)).zero }

/-- Image of `d_v^{0, q-1}` inside `K^{0, q}` (trivial at `q = 0` since `K^{0, -1} = 0`). -/
def InImDv0 (K : DoubleComplex3) : (q : Nat) → (K.obj_0 q).A → Prop
  | 0, x => x = (K.obj_0 0).zero
  | q + 1, x => ∃ z : (K.obj_0 q).A, (K.dv_0 q).fn z = x

/-- `E_1^{0, 0} = ker(d_v^{0, 0})` (since `K^{0, -1} = 0`). -/
abbrev E1_00 (K : DoubleComplex3) := Zv0 K 0

/-- `E_2^{0, q}` equivalence relation on `ker(d_v^{0, q})`: modulo `im(d_v^{0, q-1}) + d_h(ker d_v^{-1, q})`. -/
def e2_0Rel (K : DoubleComplex3) (q : Nat) (x y : Zv0 K q) : Prop :=
  ∃ (v : (K.obj_0 q).A) (w : (K.obj_m1 q).A),
    InImDv0 K q v ∧
    (K.dv_m1 q).fn w = (K.obj_m1 (q + 1)).zero ∧
    (K.obj_0 q).add v ((K.dh_m1 q).fn w) = (K.obj_0 q).add x.1 ((K.obj_0 q).neg y.1)

/-- Carrier of `E_2^{0, q}`. -/
def E2_0 (K : DoubleComplex3) (q : Nat) : Type := Quot (e2_0Rel K q)

/-- Canonical class in `E_2^{0, q}`. -/
def e2_0Mk (K : DoubleComplex3) (q : Nat) (x : Zv0 K q) : E2_0 K q := Quot.mk (e2_0Rel K q) x

/-- Zero class in `E_2^{0, q}`. -/
def e2_0Zero (K : DoubleComplex3) (q : Nat) : E2_0 K q :=
  e2_0Mk K q ⟨(K.obj_0 q).zero, (K.dv_0 q).map_zero⟩

/-- Cocycles representing `E_2^{-1, 1}`: `x ∈ ker(d_v^{-1, 1})` with `d_h(x) ∈ im(d_v^{0, 0})`. -/
abbrev Z2_m11 (K : DoubleComplex3) :=
  { x : (K.obj_m1 1).A //
      (K.dv_m1 1).fn x = (K.obj_m1 2).zero ∧
      ∃ w : (K.obj_0 0).A, (K.dh_m1 1).fn x = (K.dv_0 0).fn w }

/-- `E_2^{-1, 1}` equivalence relation: modulo `im(d_v^{-1, 0}) + d_h(ker d_v^{-2, 1})`. -/
def e2_m11Rel (K : DoubleComplex3) (x y : Z2_m11 K) : Prop :=
  ∃ (z : (K.obj_m1 0).A) (w : (K.obj_m2 1).A),
    (K.dv_m2 1).fn w = (K.obj_m2 2).zero ∧
    (K.obj_m1 1).add ((K.dv_m1 0).fn z) ((K.dh_m2 1).fn w) =
      (K.obj_m1 1).add x.1 ((K.obj_m1 1).neg y.1)

/-- Carrier of `E_2^{-1, 1} = E_∞^{-1, 1}`. -/
def E2_m11 (K : DoubleComplex3) : Type := Quot (e2_m11Rel K)

/-- Canonical class in `E_2^{-1, 1}`. -/
def e2_m11Mk (K : DoubleComplex3) (x : Z2_m11 K) : E2_m11 K := Quot.mk (e2_m11Rel K) x

/-- Cocycles representing `E_2^{-2, q + 1}`: `x ∈ ker(d_v^{-2, q+1})` with `d_h(x) ∈ im(d_v^{-1, q})`. -/
abbrev Z2_m2 (K : DoubleComplex3) (q : Nat) :=
  { x : (K.obj_m2 (q + 1)).A //
      (K.dv_m2 (q + 1)).fn x = (K.obj_m2 (q + 2)).zero ∧
      ∃ w : (K.obj_m1 q).A, (K.dh_m2 (q + 1)).fn x = (K.dv_m1 q).fn w }

/-- `E_2^{-2, q + 1}` equivalence relation: modulo `im(d_v^{-2, q})`. -/
def e2_m2Rel (K : DoubleComplex3) (q : Nat) (x y : Z2_m2 K q) : Prop :=
  ∃ z : (K.obj_m2 q).A,
    (K.dv_m2 q).fn z = (K.obj_m2 (q + 1)).add x.1 ((K.obj_m2 (q + 1)).neg y.1)

/-- Carrier of `E_2^{-2, q + 1}`. -/
def E2_m2 (K : DoubleComplex3) (q : Nat) : Type := Quot (e2_m2Rel K q)

/-- Canonical class in `E_2^{-2, q + 1}`. -/
def e2_m2Mk (K : DoubleComplex3) (q : Nat) (x : Z2_m2 K q) : E2_m2 K q :=
  Quot.mk (e2_m2Rel K q) x

/-- Zero class in `E_2^{-2, q + 1}`. -/
def e2_m2Zero (K : DoubleComplex3) (q : Nat) : E2_m2 K q :=
  e2_m2Mk K q ⟨(K.obj_m2 (q + 1)).zero, (K.dv_m2 (q + 1)).map_zero,
    ⟨(K.obj_m1 q).zero, by rw [(K.dh_m2 (q + 1)).map_zero, (K.dv_m1 q).map_zero]⟩⟩

/--
Graph of the transgression differential `d_2^{-2, q+1} : E_2^{-2, q+1} → E_2^{0, q}`:
- `q = 0`: `d_2^{-2, 1} : E_2^{-2, 1} → E_2^{0, 0}`
- `q = 1`: `d_2^{-2, 2} : E_2^{-2, 2} → E_2^{0, 1}`
-/
def D2Graph (K : DoubleComplex3) (q : Nat) (a : E2_m2 K q) (b : E2_0 K q) : Prop :=
  ∃ (x : Z2_m2 K q) (u : (K.obj_m1 q).A) (w : Zv0 K q),
    a = e2_m2Mk K q x ∧
    b = e2_0Mk K q w ∧
    (K.obj_m1 (q + 1)).add ((K.dh_m2 (q + 1)).fn x.1) ((K.dv_m1 q).fn u) =
      (K.obj_m1 (q + 1)).zero ∧
    w.1 = (K.dh_m1 q).fn u

/-- `E_∞^{0, 0} = E_3^{0, 0} = E_2^{0, 0} / im(d_2^{-2, 1})`. -/
def e3_00Rel (K : DoubleComplex3) (x y : Zv0 K 0) : Prop :=
  ∃ (a : E2_m2 K 0) (z : Zv0 K 0),
    z.1 = (K.obj_0 0).add x.1 ((K.obj_0 0).neg y.1) ∧ D2Graph K 0 a (e2_0Mk K 0 z)

/-- Carrier of `E_∞^{0, 0} = E_3^{0, 0}`. -/
def E3_00 (K : DoubleComplex3) : Type := Quot (e3_00Rel K)

/-- Canonical class in `E_∞^{0, 0}`. -/
def e3_00Mk (K : DoubleComplex3) (x : Zv0 K 0) : E3_00 K := Quot.mk (e3_00Rel K) x

/-- Carrier of `E_∞^{-2, 2} = E_3^{-2, 2} = ker(d_2^{-2, 2})`. -/
abbrev E3_m22 (K : DoubleComplex3) :=
  { a : E2_m2 K 1 // D2Graph K 1 a (e2_0Zero K 1) }

theorem main :
    -- Parts I–III: General spectral sequence filtration and convergence for any 3-column double complex
    (∀ (K : DoubleComplex3),
      -- (1) Decreasing column filtration 0 = F^1 ⊆ F^0 ⊆ F^{-1} ⊆ F^{-2} = H^0(Tot(K))
      (∀ c, InF1 K c → InF0 K c) ∧
      (∀ c, InF0 K c → InFm1 K c) ∧
      (∀ c, InFm1 K c → InFm2 K c) ∧
      -- (2) Well-definedness (totality, uniqueness, additivity) of d_2 : E_2^{-2, q+1} → E_2^{0, q}
      (∀ q : Nat,
        (∀ a : E2_m2 K q, ∃ b : E2_0 K q, D2Graph K q a b) ∧
        (∀ a b1 b2, D2Graph K q a b1 → D2Graph K q a b2 → b1 = b2) ∧
        (∀ (x1 x2 x12 : Z2_m2 K q) (y1 y2 y12 : Zv0 K q),
          x12.1 = (K.obj_m2 (q + 1)).add x1.1 x2.1 →
          y12.1 = (K.obj_0 q).add y1.1 y2.1 →
          D2Graph K q (e2_m2Mk K q x1) (e2_0Mk K q y1) →
          D2Graph K q (e2_m2Mk K q x2) (e2_0Mk K q y2) →
          D2Graph K q (e2_m2Mk K q x12) (e2_0Mk K q y12))) ∧
      -- (3) Canonical isomorphism E_∞^{0, 0} ≅ F^0 (so E_∞^{0, 0} ≅ F^0 / F^1 = F^0)
      (∃ (φ0 : E3_00 K → { c : H0Tot K // InF0 K c }),
        Function.Bijective φ0 ∧
        (∀ (x : Zv0 K 0) (u : Z0Tot K),
          u.1 = ⟨(K.obj_m2 2).zero, (K.obj_m1 1).zero, x.1⟩ →
          (φ0 (e3_00Mk K x)).1 = h0Mk K u)) ∧
      -- (4) Canonical surjection E_1^{0, 0} ↠ E_∞^{0, 0} (reflecting H^0(P^2, E) ⊗ O ↠ F^0)
      (∃ (π0 : E1_00 K → E3_00 K),
        Function.Surjective π0 ∧ ∀ x : Zv0 K 0, π0 x = e3_00Mk K x) ∧
      -- (5) Canonical isomorphism F^{-1} / F^0 ≅ E_2^{-1, 1} = E_∞^{-1, 1}
      (∃ (φm1 : Fm1ModF0 K → E2_m11 K),
        Function.Bijective φm1 ∧
        (∀ (u : Z0Fm1 K) (x : Z2_m11 K),
          x.1 = u.1.1.x_m1 → φm1 (fm1ModF0Mk K u) = e2_m11Mk K x)) ∧
      -- (6) Canonical isomorphism F^{-2} / F^{-1} = H^0(Tot(K)) / F^{-1} ≅ ker(d_2^{-2, 2}) = E_∞^{-2, 2}
      (∃ (φm2 : H0ModFm1 K → E3_m22 K),
        Function.Bijective φm2 ∧
        (∀ (u : Z0Tot K) (x : Z2_m2 K 1),
          x.1 = u.1.x_m2 → (φm2 (h0ModFm1Mk K u)).1 = e2_m2Mk K 1 x)) ∧
      -- (7) Under Beilinson acyclicity H^{-1}(Tot) = 0, d_2^{-2, 1} is injective
      (IsAcyclicM1 K → ∀ a : E2_m2 K 0, D2Graph K 0 a (e2_0Zero K 0) → a = e2_m2Zero K 0) ∧
      -- (8) Under Beilinson acyclicity H^1(Tot) = 0, d_2^{-2, 2} is surjective
      (IsAcyclic1 K → ∀ b : E2_0 K 1, ∃ a : E2_m2 K 1, D2Graph K 1 a b)) ∧
    -- Part IV: Concrete 3-column double complex with H^{-1} = H^1 = 0, strict 3-step filtration
    -- 0 = F^1 ⊊ F^0 ⊊ F^{-1} ⊊ F^{-2} = H^0(Tot(K)), and nontrivial d_2^{-2, 1}
    (∃ (K : DoubleComplex3),
      IsAcyclicM1 K ∧
      IsAcyclic1 K ∧
      (∃ c0 : H0Tot K, InF0 K c0 ∧ ¬ InF1 K c0) ∧
      (∃ cm1 : H0Tot K, InFm1 K cm1 ∧ ¬ InF0 K cm1) ∧
      (∃ cm2 : H0Tot K, InFm2 K cm2 ∧ ¬ InFm1 K cm2) ∧
      (∃ (a : E2_m2 K 0) (b : E2_0 K 0), D2Graph K 0 a b ∧ b ≠ e2_0Zero K 0)) := by
  sorry

end OMA.S_mo_509294
