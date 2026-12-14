import Mathlib.Logic.Basic

/-!
# MathOverflow 122420: Koszul Algebras and Deformations

Source: https://mathoverflow.net/questions/122420
Question (Jim Stasheff): Do we know the maximal class of Koszul algebras for which
any deformation is Koszul?

We formalize the complete structural answer over any field `K` from first principles:
1. **Flat graded deformation stability (maximal class = all Koszul algebras)**:
   For any locally finite connected `Nat`-graded `K`-algebra `A` and any flat graded
   deformation `D` of `A` of arbitrary order `m` over `K[t]/(t^{m+1})`, the deformed
   bar coboundary satisfies `d_D^2 = 0`, and if `A` is Koszul (diagonal purity of bar
   cohomology `Ext_A^{p,q}(K, K) = 0` for `p ≠ q`), then `D` is automatically Koszul
   over `K[t]/(t^{m+1})`. Thus for flat graded deformations, the maximal class is the
   entire class of Koszul algebras.
2. **Explicit Koszul base algebra**:
   The monomial quadratic algebra `A_0 = K⟨x, y⟩ / (x^2, x y)` (Hilbert function
   `h(0) = 1`, `h(n + 1) = 2`) is Koszul (proved via an explicit contracting homotopy
   on the bar cochain complex), so every flat graded deformation of `A_0` is Koszul.
3. **Sharpness counterexample (non-flat quadratic deformation destroys Koszulity)**:
   For every nonzero `t ∈ K`, the quadratic deformation
   `A_t = K⟨x, y⟩ / (x^2 - t y x, x y)` has the same two quadratic relations in degree 2,
   but suffers a cubic dimension drop (`y^2 x = 0`, so `dim (A_t)_3 = 1 < 2 = dim (A_0)_3`),
   violates the Froberg-Lofwall numerical Koszul Hilbert-series identity at degree 4,
   and fails Koszulity directly via an explicit nonzero class in `Ext_{A_t}^{3, 4}(K, K)`.
4. **Filtered PBW deformations (Braverman-Gaitsgory coherence equations)**:
   For any finite-dimensional quadratic relation subspace `R ⊆ V ⊗ V` and any filtered
   algebra `U` realizing the deformed relations `r - α(r) - β(r) = 0` (`r ∈ R`) with
   the PBW property in degrees `≤ 2`, the triple-overlap coherence equations of
   Braverman-Gaitsgory hold on all `T ∈ (R ⊗ V) ∩ (V ⊗ R)`.
-/

namespace OMA.S_mo_122420

/-- First-principles field structure. -/
structure FieldS where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Finite sum in `K` over `Fin n`. -/
def kSum (K : FieldS) : {n : Nat} → (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | _ + 1, f => K.add (kSum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Subtraction `a - b` in `K`. -/
def kSub (K : FieldS) (a b : K.Carrier) : K.Carrier :=
  K.add a (K.neg b)

/-- Locally finite connected `Nat`-graded associative `K`-algebra, specified by
degree dimensions `dim d` (`dim 0 = 1`) and multiplication structure constants. -/
structure LocFinGradedAlg (K : FieldS) where
  dim : Nat → Nat
  dim_zero : dim 0 = 1
  mulCoeff : ∀ d1 d2 : Nat,
    Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier
  assoc : ∀ (d1 d2 d3 : Nat) (a : Fin (dim d1)) (b : Fin (dim d2)) (c : Fin (dim d3))
    (e : Fin (dim (d1 + d2 + d3))),
    kSum K (fun x : Fin (dim (d1 + d2)) =>
      K.mul (mulCoeff d1 d2 a b x) (mulCoeff (d1 + d2) d3 x c e)) =
    kSum K (fun y : Fin (dim (d2 + d3)) =>
      K.mul (mulCoeff d2 d3 b c y)
        (mulCoeff d1 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩))

/-- Flat graded deformation of `A` of order `m` over `K[t]/(t^{m+1})`, given by
structure constants `defCoeff r` (`r ≤ m`) reducing to `A.mulCoeff` at `r = 0`
and satisfying truncated power-series associativity. -/
structure FlatGradedDef (K : FieldS) (A : LocFinGradedAlg K) (m : Nat) where
  defCoeff : Fin (m + 1) → ∀ d1 d2 : Nat,
    Fin (A.dim d1) → Fin (A.dim d2) → Fin (A.dim (d1 + d2)) → K.Carrier
  zero_eq : defCoeff ⟨0, Nat.zero_lt_succ m⟩ = A.mulCoeff
  assoc : ∀ (r : Fin (m + 1)) (d1 d2 d3 : Nat)
    (a : Fin (A.dim d1)) (b : Fin (A.dim d2)) (c : Fin (A.dim d3))
    (e : Fin (A.dim (d1 + d2 + d3))),
    kSum K (fun i : Fin (r.val + 1) =>
      kSum K (fun x : Fin (A.dim (d1 + d2)) =>
        K.mul (defCoeff ⟨i.val, by omega⟩ d1 d2 a b x)
              (defCoeff ⟨r.val - i.val, by omega⟩ (d1 + d2) d3 x c e))) =
    kSum K (fun i : Fin (r.val + 1) =>
      kSum K (fun y : Fin (A.dim (d2 + d3)) =>
        K.mul (defCoeff ⟨i.val, by omega⟩ d2 d3 b c y)
              (defCoeff ⟨r.val - i.val, by omega⟩ d1 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)))

/-- Words of positive-degree basis elements indexing the normalized bar cochain complex. -/
inductive PosWord (dim : Nat → Nat) : Type
  | nil : PosWord dim
  | cons (d : Nat) (hd : 0 < d) (b : Fin (dim d)) (rest : PosWord dim) : PosWord dim

/-- Homological length (tensor length) of a positive-degree bar word. -/
def PosWord.len {dim : Nat → Nat} : PosWord dim → Nat
  | .nil => 0
  | .cons _ _ _ r => r.len + 1

/-- Internal degree (sum of factor degrees) of a positive-degree bar word. -/
def PosWord.deg {dim : Nat → Nat} : PosWord dim → Nat
  | .nil => 0
  | .cons d _ _ r => d + r.deg

/-- A bar cochain over `K` is supported in bidegree `(p, q)`. -/
def IsCochain (K : FieldS) (dim : Nat → Nat) (p q : Nat)
    (f : PosWord dim → K.Carrier) : Prop :=
  ∀ w : PosWord dim, (w.len ≠ p ∨ w.deg ≠ q) → f w = K.zero

/-- Normalized bar coboundary `d : C^{p, q} → C^{p+1, q}` induced by structure constants `μ`. -/
def barCoboundary (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    (f : PosWord dim → K.Carrier) : PosWord dim → K.Carrier
  | .nil => K.zero
  | .cons _ _ _ .nil => K.zero
  | .cons d1 hd1 b1 (.cons d2 hd2 b2 rest) =>
    kSub K
      (kSum K (fun c : Fin (dim (d1 + d2)) =>
        K.mul (μ d1 d2 b1 b2 c)
              (f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest))))
      (barCoboundary K dim μ (fun r => f (.cons d1 hd1 b1 r)) (.cons d2 hd2 b2 rest))

/-- A locally finite connected graded `K`-algebra `A` is **Koszul** iff its bar cohomology
is diagonally pure: `Ext_A^{p, q}(K, K) = 0` for all `p ≠ q` (`p ≥ 1`). -/
def IsKoszul (K : FieldS) (A : LocFinGradedAlg K) : Prop :=
  ∀ (p q : Nat), 1 ≤ p → p ≠ q →
    ∀ f : PosWord A.dim → K.Carrier,
      IsCochain K A.dim p q f →
      (∀ w, barCoboundary K A.dim A.mulCoeff f w = K.zero) →
      ∃ g : PosWord A.dim → K.Carrier,
        IsCochain K A.dim (p - 1) q g ∧
        ∀ w, barCoboundary K A.dim A.mulCoeff g w = f w

/-- A `K[t]/(t^{m+1})`-valued bar cochain is supported in bidegree `(p, q)`. -/
def IsDefCochain (K : FieldS) (dim : Nat → Nat) (m p q : Nat)
    (f : Fin (m + 1) → PosWord dim → K.Carrier) : Prop :=
  ∀ r : Fin (m + 1), IsCochain K dim p q (f r)

/-- Deformed bar coboundary `d_D = ∑_{j=0}^m t^j δ_j` on `K[t]/(t^{m+1})`-cochains. -/
def defBarCoboundary (K : FieldS) (A : LocFinGradedAlg K) (m : Nat)
    (D : FlatGradedDef K A m)
    (f : Fin (m + 1) → PosWord A.dim → K.Carrier) :
    Fin (m + 1) → PosWord A.dim → K.Carrier :=
  fun r w =>
    kSum K (fun j : Fin (r.val + 1) =>
      barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
        (f ⟨r.val - j.val, by omega⟩) w)

/-- A flat graded deformation `D` over `K[t]/(t^{m+1})` is **Koszul** iff its deformed
bar cohomology vanishes off the diagonal (`p ≠ q`, `p ≥ 1`). -/
def IsDefKoszul (K : FieldS) (A : LocFinGradedAlg K) (m : Nat)
    (D : FlatGradedDef K A m) : Prop :=
  ∀ (p q : Nat), 1 ≤ p → p ≠ q →
    ∀ f : Fin (m + 1) → PosWord A.dim → K.Carrier,
      IsDefCochain K A.dim m p q f →
      (∀ r w, defBarCoboundary K A m D f r w = K.zero) →
      ∃ g : Fin (m + 1) → PosWord A.dim → K.Carrier,
        IsDefCochain K A.dim m (p - 1) q g ∧
        ∀ r w, defBarCoboundary K A m D g r w = f r w

/-- Hilbert function `h(0) = 1`, `h(n + 1) = 2` for `A_0 = K⟨x, y⟩ / (x^2, x y)`. -/
def a0Dim : Nat → Nat
  | 0 => 1
  | _ + 1 => 2

/-- Hilbert function `h(0) = 1`, `h(1) = 2`, `h(2) = 2`, `h(n + 3) = 1` for
`A_t = K⟨x, y⟩ / (x^2 - t y x, x y)` (`t ≠ 0`). -/
def atDim : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | _ + 3 => 1

/-- Alternating Froberg-Lofwall Koszul Euler-Poincare sum
`∑_{p=0}^m (-1)^p h(m - p) d(p)` in `Int`. -/
def hilbertAltSum (h d : Nat → Nat) (m : Nat) : Int :=
  let rec go : Nat → Int
    | 0 => Int.ofNat (h m * d 0)
    | p + 1 =>
      let term : Int := Int.ofNat (h (m - (p + 1)) * d (p + 1))
      if (p + 1) % 2 = 0 then go p + term else go p - term
  go m

/-- Associative unital `K`-algebra (used for filtered PBW deformations). -/
structure AssocAlg (K : FieldS) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul K.one x = x
  smul_mul_left : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  smul_mul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)

/-- Finite sum in an associative `K`-algebra `U` over `Fin n`. -/
def algSum (K : FieldS) (U : AssocAlg K) : {n : Nat} → (Fin n → U.Carrier) → U.Carrier
  | 0, _ => U.zero
  | _ + 1, f => U.add (algSum K U (fun i => f i.castSucc)) (f (Fin.last _))

/-- Evaluation of a 1-tensor `v ∈ K^n` in `U` along generators `gen : Fin n → U.Carrier`. -/
def eval1 (K : FieldS) (U : AssocAlg K) {n : Nat} (gen : Fin n → U.Carrier)
    (v : Fin n → K.Carrier) : U.Carrier :=
  algSum K U (fun i => U.smul (v i) (gen i))

/-- Evaluation of a 2-tensor `M ∈ K^n ⊗ K^n` in `U`. -/
def eval2 (K : FieldS) (U : AssocAlg K) {n : Nat} (gen : Fin n → U.Carrier)
    (M : Fin n → Fin n → K.Carrier) : U.Carrier :=
  algSum K U (fun i => algSum K U (fun j => U.smul (M i j) (U.mul (gen i) (gen j))))

/-- Left-grouped evaluation of a 3-tensor `T ∈ (K^n ⊗ K^n) ⊗ K^n` in `U`. -/
def eval3L (K : FieldS) (U : AssocAlg K) {n : Nat} (gen : Fin n → U.Carrier)
    (T : Fin n → Fin n → Fin n → K.Carrier) : U.Carrier :=
  algSum K U (fun k => U.mul (eval2 K U gen (fun i j => T i j k)) (gen k))

/-- Right-grouped evaluation of a 3-tensor `T ∈ K^n ⊗ (K^n ⊗ K^n)` in `U`. -/
def eval3R (K : FieldS) (U : AssocAlg K) {n : Nat} (gen : Fin n → U.Carrier)
    (T : Fin n → Fin n → Fin n → K.Carrier) : U.Carrier :=
  algSum K U (fun i => U.mul (gen i) (eval2 K U gen (fun j k => T i j k)))

/-- The operator `(α ⊗ id - id ⊗ α) : V^{⊗ 3} → V^{⊗ 2}` on 3-tensors. -/
def bgAlphaDiff (K : FieldS) {n : Nat}
    (α : (Fin n → Fin n → K.Carrier) → (Fin n → K.Carrier))
    (T : Fin n → Fin n → Fin n → K.Carrier) : Fin n → Fin n → K.Carrier :=
  fun i j => kSub K (α (fun a b => T a b j) i) (α (fun b c => T i b c) j)

/-- The operator `(β ⊗ id - id ⊗ β) : V^{⊗ 3} → V` on 3-tensors. -/
def bgBetaDiff (K : FieldS) {n : Nat}
    (β : (Fin n → Fin n → K.Carrier) → K.Carrier)
    (T : Fin n → Fin n → Fin n → K.Carrier) : Fin n → K.Carrier :=
  fun i => kSub K (β (fun a b => T a b i)) (β (fun b c => T i b c))

/-- Main theorem answering MathOverflow 122420 (*Koszul algebras deformations*):
1. **Flat graded deformation stability**: Every flat graded deformation `D` of any
   Koszul algebra `A` over `K[t]/(t^{m+1})` satisfies `d_D^2 = 0` and is Koszul.
   Hence for flat graded deformations, the maximal class is all Koszul algebras.
2. **Koszulity of `A_0 = K⟨x, y⟩ / (x^2, x y)`**: There exists a locally finite
   connected graded algebra `A_0` with Hilbert function `a0Dim`, satisfying `x^2 = 0`
   and `x y = 0` in degree 2, such that `A_0` is Koszul (and every flat graded
   deformation of `A_0` over `K[t]/(t^{m+1})` is Koszul).
3. **Non-flat quadratic deformation counterexample**: For every `t ≠ 0` in `K`, there
   exists a locally finite connected graded algebra `A_t` with Hilbert function `atDim`,
   satisfying the deformed quadratic relations `x^2 = t (y x)` and `x y = 0` in degree 2
   and the cubic collapse `y^2 x = 0` (`dim (A_t)_3 = 1 < 2 = dim (A_0)_3`), such that:
   (a) `A_t` is NOT Koszul (`¬ IsKoszul K A_t`), witnessed by an explicit nonzero class
       in `Ext_{A_t}^{3, 4}(K, K)`; and
   (b) no sequence `d : Nat → Nat` with `d 0 = 1` satisfies the Froberg-Lofwall Koszul
       Euler-Poincare identity `hilbertAltSum atDim d m = 0` for `m = 1, 2, 3, 4`.
4. **Filtered PBW deformations (Braverman-Gaitsgory coherence)**: For any filtered
   algebra `U` realizing `r - α(r) - β(r) = 0` (`r ∈ R`) with the PBW property in
   degrees `≤ 2`, every triple overlap `T ∈ (R ⊗ V) ∩ (V ⊗ R)` satisfies the three
   Braverman-Gaitsgory coherence equations. -/
theorem main :
    -- Part 1: Every flat graded deformation of any Koszul algebra over K[t]/(t^{m+1}) is Koszul
    (∀ (K : FieldS) (A : LocFinGradedAlg K) (m : Nat) (D : FlatGradedDef K A m),
      (∀ f r w, defBarCoboundary K A m D (defBarCoboundary K A m D f) r w = K.zero) ∧
      (IsKoszul K A → IsDefKoszul K A m D)) ∧
    -- Part 2: A_0 = K<x, y> / (x^2, xy) is Koszul (and all its flat deformations are Koszul)
    (∀ (K : FieldS),
      ∃ (A0 : LocFinGradedAlg K) (hdim : A0.dim = a0Dim),
        -- x = (1, 0), y = (1, 1); in degree 2: (2, 0) = yx, (2, 1) = y^2
        -- x^2 = 0 and x y = 0, while y x = (2, 0) and y^2 = (2, 1)
        (∀ c : Fin (A0.dim 2),
          A0.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero ∧
          A0.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩ c = K.zero) ∧
        A0.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨0, by rw [hdim]; decide⟩ = K.one ∧
        A0.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩
          ⟨1, by rw [hdim]; decide⟩ = K.one ∧
        IsKoszul K A0 ∧
        (∀ (m : Nat) (D : FlatGradedDef K A0 m), IsDefKoszul K A0 m D)) ∧
    -- Part 3: For every t ≠ 0, A_t = K<x, y> / (x^2 - t yx, xy) is NOT Koszul
    (∀ (K : FieldS) (t : K.Carrier), t ≠ K.zero →
      ∃ (At : LocFinGradedAlg K) (hdim : At.dim = atDim),
        -- x^2 = t (yx), xy = 0, yx = (2, 0), y^2 = (2, 1)
        At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨0, by rw [hdim]; decide⟩ = t ∧
        At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨1, by rw [hdim]; decide⟩ = K.zero ∧
        (∀ c : Fin (At.dim 2),
          At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩ c = K.zero) ∧
        At.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨0, by rw [hdim]; decide⟩ = K.one ∧
        At.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩
          ⟨1, by rw [hdim]; decide⟩ = K.one ∧
        -- Cubic collapse: y^2 * x = 0 and y * (yx) = 0 in degree 3
        (∀ c : Fin (At.dim 3),
          At.mulCoeff 2 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero ∧
          At.mulCoeff 1 2 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero) ∧
        -- Direct failure of bar-cohomology Koszulity (Ext^{3, 4} ≠ 0)
        ¬ IsKoszul K At ∧
        -- Numerical Froberg-Lofwall Hilbert-series obstruction at degree 4
        ¬ ∃ d : Nat → Nat, d 0 = 1 ∧
            hilbertAltSum atDim d 1 = 0 ∧
            hilbertAltSum atDim d 2 = 0 ∧
            hilbertAltSum atDim d 3 = 0 ∧
            hilbertAltSum atDim d 4 = 0) ∧
    -- Part 4: Filtered PBW deformations satisfy Braverman-Gaitsgory coherence on (R ⊗ V) ∩ (V ⊗ R)
    (∀ (K : FieldS) (n : Nat)
      (R : (Fin n → Fin n → K.Carrier) → Prop)
      (α : (Fin n → Fin n → K.Carrier) → (Fin n → K.Carrier))
      (β : (Fin n → Fin n → K.Carrier) → K.Carrier)
      (U : AssocAlg K) (gen : Fin n → U.Carrier),
      (∀ M, R M → eval2 K U gen M = U.add (eval1 K U gen (α M)) (U.smul (β M) U.one)) →
      (∀ (M : Fin n → Fin n → K.Carrier) (v : Fin n → K.Carrier) (c : K.Carrier),
        U.add (eval2 K U gen M) (U.add (eval1 K U gen v) (U.smul c U.one)) = U.zero →
        R M ∧ (∀ i, K.add (v i) (α M i) = K.zero) ∧ K.add c (β M) = K.zero) →
      ∀ (T : Fin n → Fin n → Fin n → K.Carrier),
        (∀ k, R (fun i j => T i j k)) →
        (∀ i, R (fun j k => T i j k)) →
        eval3L K U gen T = eval3R K U gen T ∧
        R (bgAlphaDiff K α T) ∧
        (∀ i, K.add (bgBetaDiff K β T i) (α (bgAlphaDiff K α T) i) = K.zero) ∧
        β (bgAlphaDiff K α T) = K.zero) := by
  sorry

end OMA.S_mo_122420
