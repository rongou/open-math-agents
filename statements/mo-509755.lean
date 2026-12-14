import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow 509755:
## What are the terms in the Eagon–Northcott complex?

For a morphism `φ : E → F` of locally free modules (vector bundles on a scheme or stack `X`)
of ranks `e ≤ f`, the degeneracy locus `D ⊆ X` where `φ` drops rank to at most `e - 1`
(equivalently, has nontrivial kernel on fibers) is cut out by the ideal `I_e(φ)` of `e × e`
minors of `φ`, which coincides with the ideal of `e × e` minors of the dual map `φ∨ : F∨ → E∨`
of ranks `f ≥ e` (Eisenbud, *Commutative Algebra*, A2.6).

The Eagon–Northcott complex `EN(φ)` has finite length `c = f - e + 1` with terms:
- `EN_0(φ) = O_X` (rank `1`),
- `EN_k(φ) = D_{k-1}(E) ⊗ Λ^{e+k-1}(F∨) ⊗ Λ^e(E)` for `1 ≤ k ≤ f - e + 1`,
  where `D_{k-1}(E) = (Sym^{k-1}(E∨))∨` is the `(k-1)`-st divided power of `E`
  (rank `C(e + k - 2, k - 1) * C(f, e + k - 1)`),
and vanishes in degrees `k > f - e + 1`.

When `EN(φ)` is exact (e.g. when `D` has the expected codimension `f - e + 1`), it gives an
exact finite resolution of `O_D`, yielding the finite alternating sum in `K_0(X)` (avoiding
infinite sums on stacks):
`[O_D] = [O_X] + ∑_{k=1}^{f-e+1} (-1)^k [D_{k-1}(E) ⊗ Λ^{e+k-1}(F∨) ⊗ Λ^e(E)]`.

We formalize five comprehensive parts:
1. Explicit construction of the Eagon–Northcott chain complex `EN(A)` over any commutative
   ring `R` for any `f × e` matrix `A` (`1 ≤ e ≤ f`), proving `d_{k-1} ∘ d_k = 0` in all
   degrees (including `d_1 ∘ d_2 = 0` via the Laplace expansion / repeated-column determinant
   identity) and `im(d_1) = I_e(A)` (the ideal of `e × e` minors cutting out `D`).
2. Exact basis cardinalities `|ENBasis e f k| = C(e + k - 2, k - 1) * C(f, e + k - 1)` for
   `1 ≤ k ≤ f - e + 1`, emptiness for `k > f - e + 1`, and vanishing of the alternating
   rank Euler characteristic `1 + ∑_{k=1}^{f-e+1} (-1)^k rank(EN_k) = 0`.
3. Acyclicity away from `D`: for the canonical full-rank inclusion `ι_{e,f} : R^e ↪ R^f`,
   an explicit contracting homotopy `h_k : EN_k → EN_{k+1}` proving `d_{k+1} h_k + h_{k-1} d_k = id`
   at every degree `k` and `I_e(ι_{e,f}) = R`.
4. Classical boundary cases: `e = 1` recovers the Koszul complex of rank `C(f, k)` whose `d_1`
   is the row of entries of `A`; `e = f` recovers the 2-term determinantal hypersurface complex
   `0 → R --(det A)--> R → 0`.
5. Exact finite `K_0` formula: in any Grothendieck group `K_0` with short-exact-sequence
   additivity, any finite exact Eagon–Northcott resolution of `O_D` satisfies the finite sum
   `[O_D] = [O_X] + ∑_{k=1}^{f-e+1} (-1)^k [EN_k(E, F)]`.
-/

namespace OMA.S_mo_509755

/-- A commutative ring with unity. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum in a commutative ring indexed by `Fin n`. -/
def finSum {R : CRing} : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Finite sum of natural numbers indexed by `Fin n`. -/
def natSum : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Sign `(-1)^k` in a commutative ring. -/
def ringSign (R : CRing) (k : Nat) : R.Carrier :=
  if k % 2 = 0 then R.one else R.neg R.one

/-- Binomial coefficient `C(n, k)`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Alternating integer sum `∑_{i=0}^{n-1} (-1)^i f(i)`. -/
def intAltSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intAltSum n f + (if n % 2 = 0 then f n else -f n)

/-- Order-preserving injection `Fin n ↪ Fin (n + 1)` skipping `r`. -/
def finSkip {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < r.val then ⟨i.val, Nat.lt_trans h r.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- `(n × n)` submatrix obtained by deleting row `r` and column `c`. -/
def matMinor {R : CRing} {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → R.Carrier)
    (r c : Fin (n + 1)) : Fin n → Fin n → R.Carrier :=
  fun i j => M (finSkip r i) (finSkip c j)

/-- Determinant of an `n × n` matrix over a commutative ring via Laplace expansion on column 0. -/
def matDet {R : CRing} : ∀ {n : Nat}, (Fin n → Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.one
  | n + 1, M =>
    finSum fun i : Fin (n + 1) =>
      R.mul (ringSign R i.val)
        (R.mul (M i ⟨0, Nat.zero_lt_succ n⟩) (matDet (matMinor M i ⟨0, Nat.zero_lt_succ n⟩)))

/-- Number of `true` entries in a Boolean mask `S : Fin f → Bool`. -/
def boolCount {f : Nat} (S : Fin f → Bool) : Nat :=
  natSum (fun i : Fin f => if S i then 1 else 0)

/-- Number of `true` entries strictly before index `i` in `S`. -/
def boolPos {f : Nat} (S : Fin f → Bool) (i : Fin f) : Nat :=
  natSum (fun j : Fin f => if j.val < i.val ∧ S j = true then 1 else 0)

/-- Insert index `i` into mask `S`. -/
def maskInsert {f : Nat} (S : Fin f → Bool) (i : Fin f) : Fin f → Bool :=
  fun x => if x = i then true else S x

/-- Increment coordinate `j` of a multi-index `α : Fin e → Nat`. -/
def multiInc {e : Nat} (α : Fin e → Nat) (j : Fin e) : Fin e → Nat :=
  fun x => if x = j then α x + 1 else α x

/-- Strictly increasing `p`-element subsets of `Fin f`, represented as Boolean masks. -/
structure SubMask (f p : Nat) where
  mask : Fin f → Bool
  card_eq : boolCount mask = p

/-- Strictly increasing enumeration of the `p` elements in a `SubMask f p`. -/
def nthTrueAux {f : Nat} (S : Fin f → Bool) : ∀ (n : Nat), n ≤ f → Nat → Nat
  | 0, _, _ => 0
  | n + 1, hle, target =>
    let idx : Fin f := ⟨f - (n + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) hle) (Nat.zero_lt_succ n)⟩
    if S idx = true then
      if target = 0 then idx.val
      else nthTrueAux S n (Nat.le_of_succ_le hle) (target - 1)
    else
      nthTrueAux S n (Nat.le_of_succ_le hle) target

/-- Bound lemma ensuring `nthTrueAux` stays in `Fin f`. -/
def nthTrueFin {f p : Nat} (S : SubMask f p) (k : Fin p) : Fin f :=
  let v := nthTrueAux S.mask f (Nat.le_refl f) k.val
  if h : v < f then ⟨v, h⟩ else ⟨0, by
    cases f with
    | zero =>
      have h0 : boolCount S.mask = 0 := rfl
      rw [S.card_eq] at h0
      exact False.elim (Nat.not_lt_zero k.val (h0 ▸ k.isLt))
    | succ _ => exact Nat.zero_lt_succ _⟩

/-- The `e × e` submatrix of an `f × e` matrix `A` selected by row mask `S : SubMask f e`. -/
def subMat {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (S : SubMask f e) :
    Fin e → Fin e → R.Carrier :=
  fun i j => A (nthTrueFin S i) j

/-- The `e × e` minor `det(A_S)` of an `f × e` matrix `A` on row subset `S : SubMask f e`. -/
def minorDet {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (S : SubMask f e) : R.Carrier :=
  matDet (subMat A S)

/-- Basis element of degree `k ≥ 1` of the Eagon–Northcott complex `EN_k(φ)`:
a pair `(α, S)` where `α : Fin e → Nat` with `∑ α = k - 1` indexes `D_{k-1}(E)`
and `S : SubMask f (e + k - 1)` indexes `Λ^{e+k-1}(F∨) ⊗ Λ^e(E)`. -/
structure ENBasis (e f k : Nat) where
  alpha : Fin e → Nat
  alpha_sum : natSum alpha = k - 1
  rows : SubMask f (e + k - 1)

/-- Unified basis index type for `EN_k(φ)`: `PUnit` for `k = 0`, `ENBasis e f k` for `k ≥ 1`. -/
def ENIdx (e f : Nat) : Nat → Type
  | 0 => PUnit
  | k + 1 => ENBasis e f (k + 1)

/-- The `k`-th free module `EN_k(φ)` over `R`, represented as functions `ENIdx e f k → R`. -/
def ENMod (R : CRing) (e f k : Nat) : Type :=
  ENIdx e f k → R.Carrier

/-- Zero vector in `ENMod R e f k`. -/
def enZero (R : CRing) (e f k : Nat) : ENMod R e f k :=
  fun _ => R.zero

/-- Pointwise addition in `ENMod R e f k`. -/
def enAdd {R : CRing} {e f k : Nat} (u v : ENMod R e f k) : ENMod R e f k :=
  fun b => R.add (u b) (v b)

/-- Pointwise scalar multiplication in `ENMod R e f k`. -/
def enSmul {R : CRing} {e f k : Nat} (r : R.Carrier) (u : ENMod R e f k) : ENMod R e f k :=
  fun b => R.mul r (u b)

/-- List of all `p`-element Boolean masks on `Fin f`. -/
def enumMasks : ∀ (f : Nat), Nat → List (Fin f → Bool)
  | 0, 0 => [fun i => Fin.elim0 i]
  | 0, _ + 1 => []
  | _ + 1, 0 => [fun _ => false]
  | f + 1, p + 1 =>
    (enumMasks f p).map (fun m i => if h : i.val < f then m ⟨i.val, h⟩ else true) ++
    (enumMasks f (p + 1)).map (fun m i => if h : i.val < f then m ⟨i.val, h⟩ else false)

/-- Sum of a ring-valued function over a list. -/
def listSum {R : CRing} {α : Type} (l : List α) (g : α → R.Carrier) : R.Carrier :=
  l.foldr (fun a acc => R.add (g a) acc) R.zero

/-- Helper: `boolCount` of a mask in `enumMasks f p` is `p` (stated as a constructive check). -/
def maskMinorOrZero {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier)
    (m : Fin f → Bool) : R.Carrier :=
  if h : boolCount m = e then minorDet A ⟨m, h⟩ else R.zero

/-- Degree-1 Eagon–Northcott differential `d_1 : EN_1(A) → EN_0(A) = R`,
sending a basis element `(0, S)` to the `e × e` minor `det(A_S)`. -/
def enDiff1 {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier)
    (v : ENMod R e f 1) : ENMod R e f 0 :=
  fun _ =>
    listSum (enumMasks f e) fun m =>
      if h : boolCount m = e then
        let b : ENBasis e f 1 :=
          { alpha := fun _ => 0
            alpha_sum := by
              have h0 : ∀ n : Nat, natSum (fun _ : Fin n => 0) = 0 := by
                intro n
                induction n with
                | zero => rfl
                | succ n ih => exact ih
              exact h0 e
            rows := ⟨m, h⟩ }
        R.mul (v b) (minorDet A ⟨m, h⟩)
      else R.zero

/-- Higher Eagon–Northcott differential `d_{k+2} : EN_{k+2}(A) → EN_{k+1}(A)` (for `k ≥ 0`),
defined by Koszul contraction along `A`:
`(d_{k+2} v)(α', S') = ∑_{j < e} ∑_{i < f, S' i = false} (-1)^{pos(S' ∪ {i}, i)} A_{i,j} v(α' + δ_j, S' ∪ {i})`. -/
def enDiffSucc {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (k : Nat)
    (v : ENMod R e f (k + 2)) : ENMod R e f (k + 1) :=
  fun b' =>
    finSum fun j : Fin e =>
      finSum fun i : Fin f =>
        if b'.rows.mask i = false then
          let α := multiInc b'.alpha j
          let m := maskInsert b'.rows.mask i
          if hα : natSum α = k + 1 then
            if hm : boolCount m = e + (k + 1) then
              R.mul (ringSign R (boolPos m i))
                (R.mul (A i j) (v ⟨α, hα, ⟨m, hm⟩⟩))
            else R.zero
          else R.zero
        else R.zero

/-- Unified Eagon–Northcott differential `d_{k+1} : EN_{k+1}(A) → EN_k(A)`. -/
def enDiff {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) :
    ∀ k : Nat, ENMod R e f (k + 1) → ENMod R e f k
  | 0 => enDiff1 A
  | k + 1 => enDiffSucc A k

/-- Membership in the determinantal ideal `I_e(A) ⊆ R` generated by all `e × e` minors of `A`
(defining the degeneracy locus `D = V(I_e(A))` where `rank(A) ≤ e - 1`). -/
def InMinorIdeal {R : CRing} {f e : Nat} (A : Fin f → Fin e → R.Carrier) (x : R.Carrier) : Prop :=
  ∃ coeff : (Fin f → Bool) → R.Carrier,
    x = listSum (enumMasks f e) (fun m => R.mul (coeff m) (maskMinorOrZero A m))

/-- The canonical full-rank inclusion matrix `ι_{e,f} : R^e ↪ R^f` (`(ι_{e,f})_{i,j} = δ_{i,j}`). -/
def canonInclMat (R : CRing) (f e : Nat) : Fin f → Fin e → R.Carrier :=
  fun i j => if i.val = j.val then R.one else R.zero

/-- An abelian group (used for the Grothendieck group `K_0`). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero

/-- Alternating sum `∑_{i=0}^{n-1} (-1)^i g(i)` in an abelian group. -/
def abAltSum (G : AbGrp) : Nat → (Nat → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | n + 1, g => G.add (abAltSum G n g) (if n % 2 = 0 then g n else G.neg (g n))

/-- A Grothendieck group `K_0` of an exact category: objects `Obj`, a zero object `zeroObj`,
short exact sequences `IsSES A B C`, and a class map `cl : Obj → K0.Carrier` satisfying
`cl zeroObj = 0` and `cl B = cl A + cl C` for every short exact sequence `0 → A → B → C → 0`. -/
structure K0Structure where
  Obj : Type
  zeroObj : Obj
  IsSES : Obj → Obj → Obj → Prop
  K0 : AbGrp
  cl : Obj → K0.Carrier
  cl_zero : cl zeroObj = K0.zero
  cl_ses : ∀ {A B C}, IsSES A B C → cl B = K0.add (cl A) (cl C)

/-- A finite exact resolution `0 → P_c → ... → P_1 → P_0 → M → 0` of length `c` in `K`,
witnessed by syzygies `syz 0 = M`, `syz (c + 1) = zeroObj`, and short exact sequences
`0 → syz (k + 1) → P k → syz k → 0` for `0 ≤ k ≤ c`. -/
structure FiniteExactRes (K : K0Structure) (c : Nat) (M : K.Obj) (P : Nat → K.Obj) where
  syz : Nat → K.Obj
  syz_zero : syz 0 = M
  syz_top : syz (c + 1) = K.zeroObj
  ses : ∀ k : Nat, k ≤ c → K.IsSES (syz (k + 1)) (P k) (syz k)

/-- Bijection between a finite type `α` and `Fin n` (constructive cardinality witness). -/
structure FinCard (α : Type) (n : Nat) where
  toFin : α → Fin n
  ofFin : Fin n → α
  left_inv : ∀ a, ofFin (toFin a) = a
  right_inv : ∀ i, toFin (ofFin i) = i

/--
**Main Theorem (MO 509755 — Eagon–Northcott Complex for `e ≤ f` and Finite `K_0` Formula)**:

1. **Chain Complex & Degeneracy Ideal**: For every commutative ring `R`, `1 ≤ e ≤ f`, and every
   `f × e` matrix `A`, the Eagon–Northcott complex `EN(A)` is a chain complex (`d_k ∘ d_{k+1} = 0`
   for all `k`), `d_k` is `R`-linear, and `im(d_1) = I_e(A)` (the ideal of `e × e` minors).
2. **Exact Ranks & Vanishing Euler Characteristic**: For all `1 ≤ e ≤ f`,
   - `ENBasis e f k` has constructive cardinality `C(e + k - 2, k - 1) * C(f, e + k - 1)` for
     `1 ≤ k ≤ f - e + 1`,
   - `ENBasis e f k` is empty for `k > f - e + 1`,
   - the alternating sum of ranks `1 + ∑_{k=1}^{f-e+1} (-1)^k C(e+k-2, k-1) C(f, e+k-1) = 0`.
3. **Acyclicity Away from `D`**: For the canonical full-rank inclusion `ι_{e,f} : R^e ↪ R^f`,
   there exists a contracting homotopy `h_k : EN_k → EN_{k+1}` such that
   `d_1 (h_0 x) = x` and `d_{k+2} (h_{k+1} v) + h_k (d_{k+1} v) = v` for all `k`, and
   `InMinorIdeal (canonInclMat R f e) R.one`.
4. **Classical Boundary Cases**:
   - When `e = 1` (Koszul complex), `ENBasis 1 f k` has cardinality `C(f, k)` for `1 ≤ k ≤ f`,
     and `InMinorIdeal A x` holds iff `x` is an `R`-linear combination of the `f` entries
     `A i 0` of `A`.
   - When `e = f` (determinantal hypersurface), `ENBasis e e 1` has cardinality `1`,
     `ENBasis e e k` is empty for `k ≥ 2`, and `d_1` sends the unique basis vector to `matDet A`.
5. **Finite `K_0` Formula (Valid on Any Scheme or Stack)**: For any `K0Structure` `K`, any
   `1 ≤ e ≤ f`, any module `O_D`, and any Eagon–Northcott terms `EN : Nat → K.Obj` forming
   a `FiniteExactRes K (f - e + 1) O_D EN`, we have the exact finite sum in `K_0`:
   `K.cl O_D = abAltSum K.K0 (f - e + 2) (fun k => K.cl (EN k))`.
-/
theorem main :
    -- Part 1: Chain complex (d² = 0), R-linearity, and im(d_1) = I_e(A)
    (∀ (R : CRing) (e f : Nat) (_ : 1 ≤ e) (_ : e ≤ f) (A : Fin f → Fin e → R.Carrier),
      (∀ (k : Nat) (v : ENMod R e f (k + 2)),
        enDiff A k (enDiff A (k + 1) v) = enZero R e f k) ∧
      (∀ (k : Nat) (r : R.Carrier) (u v : ENMod R e f (k + 1)),
        enDiff A k (enAdd u v) = enAdd (enDiff A k u) (enDiff A k v) ∧
        enDiff A k (enSmul r u) = enSmul r (enDiff A k u)) ∧
      (∀ x : R.Carrier, (∃ v : ENMod R e f 1, enDiff A 0 v PUnit.unit = x) ↔
        InMinorIdeal A x)) ∧
    -- Part 2: Exact ranks, finite length f - e + 1, and vanishing rank Euler characteristic
    (∀ (e f : Nat) (_ : 1 ≤ e) (_ : e ≤ f),
      (∀ k : Nat, 1 ≤ k → k ≤ f - e + 1 →
        Nonempty (FinCard (ENBasis e f k) (natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1)))) ∧
      (∀ k : Nat, f - e + 1 < k → ENBasis e f k → False) ∧
      intAltSum (f - e + 2) (fun k =>
        if k = 0 then (1 : Int)
        else ((natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1) : Nat) : Int)) = 0) ∧
    -- Part 3: Acyclicity (explicit contracting homotopy) for full-rank inclusion ι_{e,f}
    (∀ (R : CRing) (e f : Nat) (_ : 1 ≤ e) (_ : e ≤ f),
      (∃ h : ∀ k : Nat, ENMod R e f k → ENMod R e f (k + 1),
        (∀ v : ENMod R e f 0, enDiff (canonInclMat R f e) 0 (h 0 v) = v) ∧
        (∀ (k : Nat) (v : ENMod R e f (k + 1)),
          enAdd (enDiff (canonInclMat R f e) (k + 1) (h (k + 1) v))
                (h k (enDiff (canonInclMat R f e) k v)) = v)) ∧
      InMinorIdeal (canonInclMat R f e) R.one) ∧
    -- Part 4: Classical special cases e = 1 (Koszul) and e = f (determinant)
    (∀ (R : CRing) (f : Nat) (_ : 1 ≤ f) (A : Fin f → Fin 1 → R.Carrier),
      (∀ k : Nat, 1 ≤ k → k ≤ f → Nonempty (FinCard (ENBasis 1 f k) (natChoose f k))) ∧
      (∀ x : R.Carrier, InMinorIdeal A x ↔
        ∃ c : Fin f → R.Carrier,
          x = finSum (fun i : Fin f => R.mul (c i) (A i ⟨0, Nat.zero_lt_one⟩)))) ∧
    (∀ (R : CRing) (e : Nat) (_ : 1 ≤ e) (A : Fin e → Fin e → R.Carrier),
      Nonempty (FinCard (ENBasis e e 1) 1) ∧
      (∀ k : Nat, 2 ≤ k → ENBasis e e k → False) ∧
      enDiff A 0 (fun _ => R.one) PUnit.unit = matDet A) ∧
    -- Part 5: Exact finite K_0 formula for any Eagon–Northcott resolution (schemes & stacks)
    (∀ (K : K0Structure) (e f : Nat) (_ : 1 ≤ e) (_ : e ≤ f)
       (O_D : K.Obj) (EN : Nat → K.Obj),
      FiniteExactRes K (f - e + 1) O_D EN →
      K.cl O_D = abAltSum K.K0 (f - e + 2) (fun k => K.cl (EN k))) := by
  sorry

end OMA.S_mo_509755
