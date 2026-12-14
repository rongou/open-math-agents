import Mathlib.Data.Int.Basic

/-!
# Strictly Unital A-infinity Algebras and the Bar Coalgebra (MathOverflow 214990)

In MathOverflow 214990, the question asks how a unital differential graded algebra (DGA) `B`
with strict unit `1 ∈ B⁰` gives rise to a strictly unital `A_∞`-algebra via the non-unital
bar coalgebra `T_+(B[1]) = ⨁_{n ≥ 1} (B[1])^{⊗ n}` versus the counital coaugmented tensor
coalgebra `T(B[1]) = R ⊕ T_+(B[1])`.

We formalize:
1. **Graded modules and unital DGAs**: `GradedMod` and `GradedDGA` over `ℤ` with Koszul signs
   `koszulSign k = (-1)^k` and shifted degree `deg(x) - 1` on `B[1]`.
2. **Stasheff `A_∞`-relations**: `stasheffSum` over all decompositions `xs = u ++ v ++ w`
   (`v` non-empty) on `B[1]`.
3. **DGA to strictly unital `A_∞`-algebra**: Setting `m₁(x) = d(x)`,
   `m₂(x, y) = (-1)^{|x|} (x · y)`, and `m_k = 0` for `k ≠ 1, 2`, every unital DGA satisfies:
   - the full Stasheff `A_∞`-identity `stasheffSum = 0` for all word lengths;
   - the strict unit axioms `m₁(1) = 0`, `m₂(1, x) = x`, `m₂(x, 1) = (-1)^{|x|} x`,
     and `m_k(..., 1, ...) = 0` for `k ≥ 3`.
4. **Counital `T(B[1])` vs. non-counital `T_+(B[1])` and bar codifferential**:
   - The deconcatenation coproduct `deconcat` on `T(B[1])` is coassociative and counital
     with counit `counit [] = 1` and `counit (_ :: _) = 0`, while `deconcatPos` on `T_+(B[1])`
     splits only into non-empty factors.
   - The bar coderivation `barDiffWord` of `dgaToAInf` satisfies `barDiff² = 0` on `T_+(B[1])`
     under any multilinear evaluation `evalWordSum A φ`.
-/

namespace OMA.S_mo_214990

/-- Koszul sign `(-1)^k` for `k : Int`. -/
def koszulSign (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

/-- A `ℤ`-graded `ℤ`-module. -/
structure GradedMod where
  B : Type
  zero : B
  add : B → B → B
  neg : B → B
  smul : Int → B → B
  deg : B → Int
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_zero : ∀ a, smul a zero = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  one_smul : ∀ x, smul 1 x = x
  neg_one_smul : ∀ x, smul (-1) x = neg x
  smul_assoc : ∀ a b x, smul a (smul b x) = smul (a * b) x
  deg_smul : ∀ a x, deg (smul a x) = deg x

/-- A unital differential graded algebra `(B, d, mul, one)` over `ℤ`. -/
structure GradedDGA extends GradedMod where
  d : B → B
  mul : B → B → B
  one : B
  deg_d : ∀ x, deg (d x) = deg x + 1
  d_zero : d zero = zero
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_smul : ∀ a x, d (smul a x) = smul a (d x)
  d_sq : ∀ x, d (d x) = zero
  deg_mul : ∀ x y, deg (mul x y) = deg x + deg y
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  smul_mul : ∀ a x y, mul (smul a x) y = smul a (mul x y)
  mul_smul : ∀ a x y, mul x (smul a y) = smul a (mul x y)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  leibniz : ∀ x y, d (mul x y) = add (mul (d x) y) (smul (koszulSign (deg x)) (mul x (d y)))
  deg_one : deg one = 0
  d_one : d one = zero
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

/-- Sum of shifted degrees `∑_{x ∈ xs} (deg x - 1)` in `B[1]`. -/
def shiftedDegSum (M : GradedMod) : List M.B → Int
  | [] => 0
  | x :: xs => (M.deg x - 1) + shiftedDegSum M xs

/-- Sum of elements of `M.B` indexed by `i < bound`. -/
def sumMod (M : GradedMod) (bound : Nat) (f : Nat → M.B) : M.B :=
  match bound with
  | 0 => M.zero
  | k + 1 => M.add (sumMod M k f) (f k)

/-- Stasheff `A_∞`-relation sum on `xs : List M.B` for multilinear maps `m : List M.B → M.B`. -/
def stasheffSum (M : GradedMod) (m : List M.B → M.B) (xs : List M.B) : M.B :=
  sumMod M xs.length (fun r =>
    sumMod M (xs.length - r) (fun s0 =>
      let s := s0 + 1
      let pfx := xs.take r
      let mid := (xs.drop r).take s
      let sfx := xs.drop (r + s)
      M.smul (koszulSign (shiftedDegSum M pfx)) (m (pfx ++ [m mid] ++ sfx))))

/-- The `A_∞`-structure induced by a unital DGA `A` in the shifted bar convention. -/
def dgaToAInf (A : GradedDGA) : List A.B → A.B
  | [x] => A.d x
  | [x, y] => A.smul (koszulSign (A.deg x)) (A.mul x y)
  | _ => A.zero

/-- Deconcatenation coproduct on the counital tensor coalgebra `T(B[1])`. -/
def deconcat {α : Type} (w : List α) : List (List α × List α) :=
  (List.range (w.length + 1)).map (fun i => (w.take i, w.drop i))

/-- Counit on `T(B[1]) = ℤ ⊕ T_+(B[1])`. -/
def counit {α : Type} (w : List α) : Int :=
  if w.isEmpty then 1 else 0

/-- Reduced deconcatenation coproduct on the non-counital coalgebra `T_+(B[1])`. -/
def deconcatPos {α : Type} (w : List α) : List (List α × List α) :=
  (List.range (w.length - 1)).map (fun j => (w.take (j + 1), w.drop (j + 1)))

/-- A single bar-coderivation step on a word `w : List A.B`, returning signed words. -/
def barDiffWord (A : GradedDGA) (w : List A.B) : List (Int × List A.B) :=
  (List.range w.length).flatMap (fun r =>
    (List.range (w.length - r)).map (fun s0 =>
      let s := s0 + 1
      let pfx := w.take r
      let mid := (w.drop r).take s
      let sfx := w.drop (r + s)
      (koszulSign (shiftedDegSum A.toGradedMod pfx), pfx ++ [dgaToAInf A mid] ++ sfx)))

/-- Evaluation of a formal signed sum of words under any multilinear map `φ : List A.B → A.B`. -/
def evalWordSum (A : GradedDGA) (φ : List A.B → A.B) : List (Int × List A.B) → A.B
  | [] => A.zero
  | (c, w) :: rest => A.add (A.smul c (φ w)) (evalWordSum A φ rest)

/-- Applying `barDiffWord` twice to a word `w`. -/
def barDiffSqWord (A : GradedDGA) (w : List A.B) : List (Int × List A.B) :=
  (barDiffWord A w).flatMap (fun (c, w') =>
    (barDiffWord A w').map (fun (c', w'') => (c * c', w'')))

/-- A map `φ : List A.B → A.B` is multilinear if it respects `zero`, `add`, and `smul` in every slot. -/
def IsMultilinear (A : GradedDGA) (φ : List A.B → A.B) : Prop :=
  (∀ pfx sfx, φ (pfx ++ [A.zero] ++ sfx) = A.zero) ∧
  (∀ pfx x y sfx, φ (pfx ++ [A.add x y] ++ sfx) =
    A.add (φ (pfx ++ [x] ++ sfx)) (φ (pfx ++ [y] ++ sfx))) ∧
  (∀ pfx a x sfx, φ (pfx ++ [A.smul a x] ++ sfx) = A.smul a (φ (pfx ++ [x] ++ sfx)))

theorem main :
    (∀ (A : GradedDGA) (xs : List A.B), stasheffSum A.toGradedMod (dgaToAInf A) xs = A.zero) ∧
    (∀ (A : GradedDGA) (x : A.B) (k : Nat) (xs : List A.B),
      dgaToAInf A [A.one] = A.zero ∧
      dgaToAInf A [A.one, x] = x ∧
      dgaToAInf A [x, A.one] = A.smul (koszulSign (A.deg x)) x ∧
      (3 ≤ k → xs.length = k → A.one ∈ xs → dgaToAInf A xs = A.zero)) ∧
    (∀ {α : Type} (w : List α),
      ((deconcat w).map (fun p => (counit p.1, p.2))).head? = some (1, w) ∧
      ((deconcat w).map (fun p => (p.1, counit p.2))).getLast? = some (w, 1) ∧
      (∀ u v : List α, (u, v) ∈ deconcat w ↔ u ++ v = w) ∧
      (∀ u v : List α, (u, v) ∈ deconcatPos w ↔ u ≠ [] ∧ v ≠ [] ∧ u ++ v = w) ∧
      (∀ u v z : List α,
        (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
          (deconcat p.1).map (fun q => (q.1, (q.2, p.2)))) ↔
        (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
          (deconcat p.2).map (fun q => (p.1, (q.1, q.2)))))) ∧
    (∀ (A : GradedDGA) (φ : List A.B → A.B),
      IsMultilinear A φ → ∀ w : List A.B, evalWordSum A φ (barDiffSqWord A w) = A.zero) := by
  sorry

end OMA.S_mo_214990
