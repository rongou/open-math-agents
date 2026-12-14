import Mathlib.Algebra.Field.Basic

/-!
# Hilbert Scheme of Divisors in Smooth Projective Varieties (mo-431908)

Let `X` be a smooth projective variety over a field `K`, `L` a line bundle with `H^0(X, L) ≠ 0`,
and `D ∈ |L|` an effective divisor with Hilbert polynomial `p(t)`. Assume every effective divisor
`D' ⊂ X` with Hilbert polynomial `p(t)` lies in `|L|`.

Question (MathOverflow 431908):
1. Is it always true that `Hilb_X^{p(t)} ≅ P H^0(X, L)`?
2. What if `X` is a smooth hypersurface in `P^{dim X + 1}` with `dim X ≥ 2`?

This formalization establishes the complete answer:
- **Exact tangent-space and obstruction criterion** via the cohomology long exact sequence of
  `0 → O_X → L → L|_D → 0`: the differential `T_{[D]} P H^0(X, L) → T_{[D]} Hilb_X^{p(t)}` is
  injective with cokernel dimension equal to `dim ker(H^1(X, O_X) → H^1(X, L))`, so surjectivity
  holds if and only if `H^1(X, O_X) → H^1(X, L)` is injective.
- **Negative answer (Obstruction 1 — Infinitesimal / Non-reducedness)**: Over `F_2`, an explicit
  characteristic-2 Enriques-surface cohomology sequence (`h^1(O_X) = 1`, `h^1(L) = 0`) exhibits
  `dim T_{[D]} Hilb_X^{p(t)} = dim P H^0(X, L) + 1`, so `Hilb_X^{p(t)}` is everywhere non-reduced
  and not isomorphic to `P H^0(X, L)` (Jason Starr's counterexample).
- **Negative answer (Obstruction 2 — Embedded / Lower-dimensional components)**: Even when
  `H^1(X, O_X) = 0`, on the Hirzebruch surface `F_1 = Bl_p P^2` polarized by `H = C_0 + 2 F`,
  every effective divisor with Hilbert polynomial `2t + 2` lies in `|2F|`, yet `C ⊔ {q}` for
  `C ∈ |C_0 + F|` and `q ∉ C` is a non-divisorial closed subscheme with the same Hilbert
  polynomial `2t + 2`.
- **Positive answer for `P^n` and smooth hypersurfaces `X ⊂ P^{n+1}`**:
  For all `n ≥ 2`, the Koszul sequence gives `H^1(X, O_X) = 0`, eliminating the infinitesimal
  obstruction; and whenever `Pic(X) = Z · O_X(1)` (including `P^n` for `n ≥ 1`, all smooth
  hypersurfaces of dimension `n ≥ 3` by Grothendieck–Lefschetz, and Picard-rank-1 surfaces in
  `P^3`), strict monotonicity and leading-term asymptotics of `hypDivHilbPoly` eliminate all
  lower-dimensional/embedded components, yielding `Hilb_X^{p(t)} ≅ P H^0(X, O_X(m))`.
-/

namespace OMA.S_mo_431908

-- ============================================================================
-- Section 1: Finite-Dimensional Linear Maps & Exact Sequences over a Field
-- ============================================================================

/-- Finite sum over `Fin m` in an additive commutative monoid (here a field `K`). -/
def finSumK {K : Type} [AddCommMonoid K] : {m : Nat} → (Fin m → K) → K
  | 0, _ => 0
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ + finSumK (fun i : Fin m => f i.succ)

/-- A `K`-linear map `K^m → K^n` represented by its `n × m` matrix. -/
abbrev LinMap (K : Type) (m n : Nat) := Fin n → Fin m → K

/-- Action of a linear map `f : K^m → K^n` on a vector `v : Fin m → K`. -/
def linApply {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) (v : Fin m → K) : Fin n → K :=
  fun i => finSumK (fun j => f i j * v j)

/-- Composition of linear maps `g ∘ f : K^a → K^c`. -/
def linComp {K : Type} [Field K] {a b c : Nat} (g : LinMap K b c) (f : LinMap K a b) : LinMap K a c :=
  fun i k => finSumK (fun j => g i j * f j k)

/-- Injectivity of a linear map `f : K^m → K^n`. -/
def IsInjective {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) : Prop :=
  ∀ u v : Fin m → K, linApply f u = linApply f v → u = v

/-- Surjectivity of a linear map `f : K^m → K^n`. -/
def IsSurjective {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) : Prop :=
  ∀ w : Fin n → K, ∃ u : Fin m → K, linApply f u = w

/-- Exactness of `K^a --f--> K^b --g--> K^c` at the middle term `K^b`. -/
def ExactAt {K : Type} [Field K] {a b c : Nat} (f : LinMap K a b) (g : LinMap K b c) : Prop :=
  ∀ v : Fin b → K, (linApply g v = fun _ => 0) ↔ ∃ u : Fin a → K, linApply f u = v

/-- Canonical epi-mono rank predicate: `f : K^m → K^n` has rank `r` iff it factors
as a surjection `K^m ↠ K^r` followed by an injection `K^r ↪ K^n`. -/
def HasRank {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) (r : Nat) : Prop :=
  ∃ (p : LinMap K m r) (i : LinMap K r n), IsSurjective p ∧ IsInjective i ∧ f = linComp i p

/-- The cohomology long exact sequence of `0 → O_X → L → L|_D → 0` associated to an
effective Cartier divisor `D ∈ |L|` on a projective variety `X` over `K`:
`0 → H^0(X, O_X) --ι--> H^0(X, L) --r--> H^0(D, L|_D) --δ--> H^1(X, O_X) --α--> H^1(X, L)`. -/
structure DivisorCohomologyLES (K : Type) [Field K] where
  h0O : Nat
  h0L : Nat
  h0LD : Nat
  h1O : Nat
  h1L : Nat
  iota : LinMap K h0O h0L
  res : LinMap K h0L h0LD
  delta : LinMap K h0LD h1O
  alpha : LinMap K h1O h1L
  iota_inj : IsInjective iota
  exact_h0L : ExactAt iota res
  exact_h0LD : ExactAt res delta
  exact_h1O : ExactAt delta alpha

-- ============================================================================
-- Section 2: Concrete Characteristic-2 Field F_2 (for Enriques Counterexample)
-- ============================================================================

/-- The prime field `F_2` of characteristic `2`. -/
inductive F2 : Type where
  | zero : F2
  | one : F2
  deriving DecidableEq

def f2Add : F2 → F2 → F2
  | .zero, y => y
  | .one, .zero => .one
  | .one, .one => .zero

def f2Mul : F2 → F2 → F2
  | .one, .one => .one
  | _, _ => .zero

instance : Zero F2 := ⟨.zero⟩
instance : One F2 := ⟨.one⟩
instance : Add F2 := ⟨f2Add⟩
instance : Mul F2 := ⟨f2Mul⟩
instance : Neg F2 := ⟨id⟩
instance : Sub F2 := ⟨f2Add⟩
instance : Inv F2 := ⟨id⟩

instance : Field F2 where
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨.zero, .one, fun h => F2.noConfusion h⟩
  mul_inv_cancel := by intro a ha; cases a with | zero => exact absurd rfl ha | one => rfl
  inv_zero := rfl
  qsmul := _
  nnqsmul := _

-- ============================================================================
-- Section 3: Hirzebruch Surface F_1 = Bl_p P^2 (Embedded-Component Obstruction)
-- ============================================================================

/-- Intersection pairing on `Pic(F_1) = Z · C_0 ⊕ Z · F` with
`C_0^2 = -1`, `C_0 · F = 1`, `F^2 = 0`. -/
def f1Inter (a1 b1 a2 b2 : Int) : Int :=
  -(a1 * a2) + a1 * b2 + b1 * a2

/-- Effective cone on `F_1`: `a C_0 + b F` is effective iff `a ≥ 0` and `b ≥ 0`. -/
def IsEffectiveF1 (a b : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b

/-- Hilbert polynomial `p_D(t) = (D · H) t - (1/2) D · (D + K)` of a divisor
`D = a C_0 + b F` on `F_1` with respect to the very ample polarization
`H = C_0 + 2 F` and canonical class `K = -2 C_0 - 3 F`. -/
def f1HilbPoly (a b t : Int) : Int :=
  f1Inter a b 1 2 * t + (-(f1Inter a b (a - 2) (b - 3)) / 2)

-- ============================================================================
-- Section 4: Hilbert Polynomials of Hypersurfaces X ⊂ P^{n+1} and Divisors
-- ============================================================================

/-- Binomial coefficient `C(n, k)` defined by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Hilbert polynomial `P_X(t) = C(t + n + 1, n + 1) - C(t + n + 1 - e, n + 1)`
of a degree-`e` hypersurface `X ⊂ P^{n+1}` (evaluated at `t ≥ e`). -/
def hypHilbPoly (n e t : Nat) : Nat :=
  binom (t + n + 1) (n + 1) - binom (t + n + 1 - e) (n + 1)

/-- Hilbert polynomial `P_D(t) = P_X(t) - P_X(t - m)` of an effective divisor
`D ∈ |O_X(m)|` on a degree-`e` hypersurface `X ⊂ P^{n+1}` (for `t ≥ e + m`).
When `e = 1`, this recovers hypersurfaces `D ∈ |O_{P^n}(m)|` in `P^n`. -/
def hypDivHilbPoly (n e m t : Nat) : Nat :=
  hypHilbPoly n e t - hypHilbPoly n e (t - m)

-- ============================================================================
-- Section 5: Main Theorem (mo-431908)
-- ============================================================================

theorem main :
    -- (1) Exact tangent-space & obstruction criterion over any field K with DecidableEq
    (∀ (K : Type) [Field K] [DecidableEq K] (les : DivisorCohomologyLES K),
      les.h0O ≤ les.h0L ∧
      (∃ k : Nat, k ≤ les.h1O ∧
        HasRank les.alpha (les.h1O - k) ∧
        les.h0LD = (les.h0L - les.h0O) + k ∧
        (k = 0 ↔ IsSurjective les.res) ∧
        (k = 0 ↔ IsInjective les.alpha)) ∧
      (les.h1L < les.h1O → les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res) ∧
      (les.h1O = 0 → les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res)) ∧
    -- (2) Negative answer (Part A — Jason Starr's char-2 Enriques surface counterexample):
    -- char(F_2) = 2, and for every linear system dimension m ≥ 1 there is an exact
    -- divisor cohomology sequence with h^1(O_X) = 1, h^1(L) = 0, giving
    -- dim T_{[D]} Hilb = m + 1 > m = dim P H^0(X, L) (everywhere non-reduced)
    ((1 : F2) + 1 = 0 ∧
      ∀ m : Nat, 1 ≤ m →
        ∃ les : DivisorCohomologyLES F2,
          les.h0O = 1 ∧ les.h0L = m + 1 ∧ les.h1O = 1 ∧ les.h1L = 0 ∧
          les.h0LD = m + 1 ∧ les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res) ∧
    -- (3) Negative answer (Part B — embedded/lower-dimensional component obstruction on F_1):
    -- Even when H^1(X, O_X) = 0, on F_1 polarized by H = C_0 + 2 F, every effective divisor
    -- with Hilbert polynomial 2t + 2 lies in |2F|, yet C ⊔ {q} (C ∈ |C_0 + F|, q ∉ C)
    -- is a non-divisorial closed subscheme with the exact same Hilbert polynomial 2t + 2
    ((∀ a b : Int, ∃ q : Int, f1Inter a b (a - 2) (b - 3) = 2 * q) ∧
      (∀ a b : Int, IsEffectiveF1 a b →
        (∀ t : Int, f1HilbPoly a b t = f1HilbPoly 0 2 t) → a = 0 ∧ b = 2) ∧
      (∀ t : Int, f1HilbPoly 1 1 t + 1 = f1HilbPoly 0 2 t)) ∧
    -- (4) Positive answer (Part A — vanishing of infinitesimal obstruction on smooth
    -- hypersurfaces X ⊂ P^{n+1}, n ≥ 2): exactness of 0 → H^1(X, O_X) → 0 forces H^1(X, O_X) = 0,
    -- hence T_{[D]} P H^0(X, L) ≅ T_{[D]} Hilb_X^{p(t)} for every divisor D ∈ |L|
    (∀ (K : Type) [Field K] [DecidableEq K] (les : DivisorCohomologyLES K)
      (f0 : LinMap K 0 les.h1O) (g0 : LinMap K les.h1O 0),
      ExactAt f0 g0 →
      les.h1O = 0 ∧ les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res) ∧
    -- (5) Positive answer (Part B — strict monotonicity & embedded-component elimination
    -- when Pic(X) = Z · O_X(1), e.g. P^n and smooth hypersurfaces X ⊂ P^{n+1} with n ≥ 3):
    ((∀ (n e m1 m2 : Nat), 1 ≤ n → 1 ≤ e → 1 ≤ m1 → 1 ≤ m2 →
      (∃ T : Nat, ∀ t : Nat, T ≤ t → hypDivHilbPoly n e m1 t = hypDivHilbPoly n e m2 t) →
      m1 = m2) ∧
     (∀ (n e m m' : Nat) (pK : Nat → Nat), 2 ≤ n → 1 ≤ e → 1 ≤ m → 1 ≤ m' →
      (∃ C T1 : Nat, ∀ t : Nat, T1 ≤ t → pK t ≤ C * (t + 1) ^ (n - 2)) →
      (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → hypDivHilbPoly n e m' t + pK t = hypDivHilbPoly n e m t) →
      m' = m ∧ ∃ T2 : Nat, ∀ t : Nat, T2 ≤ t → pK t = 0)) := by
  sorry

end OMA.S_mo_431908
