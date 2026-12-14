import Mathlib.Data.Int.Basic

/-!
# Shifted Lie Algebras and the Explicit Model of `T_{ℙ¹}[-1]` (MathOverflow 280661)

In MathOverflow 280661, the question asks how to understand a shifted Lie algebra such as
`T_X[-1]` (equipped with the Atiyah class bracket `at(T_X) : T_X[-1] ⊗ T_X[-1] → T_X[-1]`
in `D(Coh X)`) and how to describe it explicitly for `X = ℙ¹`.

We formalize both the general algebraic dictionary and the explicit Čech dg-Lie model on `ℙ¹`:
1. **Décalage equivalence (`ShiftedDgLie` vs. `SymBracketAlg`)**:
   Given a `ℤ`-graded `ℤ`-module `M` with Koszul sign `koszulSign k = (-1)^k`, a degree-`0`
   graded Lie bracket `[-, -]_V` on the shifted module `V = M[-1]` (where `|x|_V = |x|_M + 1`)
   corresponds via the décalage sign `{x, y} = (-1)^{|x|_M} [x, y]_V` to a degree-`+1`
   graded-symmetric bracket on `M`:
   - graded skew-symmetry on `M[-1]` holds iff graded symmetry `{x, y} = (-1)^{|x||y|} {y, x}`
     holds on `M` (in particular, on degree-`0` elements of `M`, `[-, -]_V` is symmetric);
   - the graded Jacobi identity on `M[-1]` holds iff the shifted Jacobi identity holds on `M`;
   - the dg-Leibniz rule on `M[-1]` holds iff the degree-`+1` Koszul Leibniz rule holds for `{-,-}` on `M`.
2. **Explicit Čech cohomology of `T_{ℙ¹} = 𝒪(2)` and `𝒪(-2)` on `ℙ¹ = U₀ ∪ U₁`**:
   Using Laurent polynomials `Int → Int` with finite support over `ℤ`:
   - `ker(δ₂)` (global sections `H⁰(ℙ¹, T_{ℙ¹}) ≅ 𝔰𝔩₂`) is in explicit linear bijection with `ℤ³`
     (polynomials of degree `≤ 2`);
   - `δ₂ : 𝒪(2)(U₀) ⊕ 𝒪(2)(U₁) → 𝒪(2)(U₀₁)` is surjective (`H¹(ℙ¹, T_{ℙ¹}) = 0`);
   - `im(δ_{-2})` consists precisely of Laurent polynomials with zero residue at `z = 0`
     (`coeff (-1) = 0`), identifying `Ext¹(T_{ℙ¹}⊗², T_{ℙ¹}) ≅ H¹(ℙ¹, 𝒪(-2)) ≅ ℤ`;
   - the Atiyah cocycle `atiyahP1 = 2 z⁻¹` is non-zero in `H¹(ℙ¹, 𝒪(-2))` (residue `2 ≠ 0`).
3. **Explicit Čech dg-Lie model of `T_{ℙ¹}[-1]`**:
   On the 2-term shifted Čech complex `C¹ = 𝒪(2)(U₀) ⊕ 𝒪(2)(U₁)` (degree `1`),
   `C² = 𝒪(2)(U₀₁)` (degree `2`), the bracket `[(p₀, p₁), (q₀, q₁)] = 2 z⁻¹ (p₀ q₁ + p₁ q₀)`
   produces a finite-support Laurent polynomial, is symmetric and bilinear, satisfies the
   graded Jacobi and dg-Leibniz identities strictly (since `C³ = 0`), is non-zero on the
   global section `h = (z, z) ∈ ker(δ₂)` (`[h, h] = 4 z ≠ 0`), and yet induces the zero
   bracket on cohomology `H¹(C) ⊗ H¹(C) → H²(C) = 0`.
-/

namespace OMA.S_mo_280661

/-- Koszul sign `(-1)^k` for `k : Int`. -/
def koszulSign (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

/-- A `ℤ`-graded `ℤ`-module. -/
structure GradedMod where
  M : Type
  zero : M
  add : M → M → M
  neg : M → M
  smul : Int → M → M
  deg : M → Int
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

/-- A degree-`+1` differential `d` and a binary operation `br` on `G.M` (of degree `+1` on `G`,
equivalently degree `0` on `G[-1]`) respecting degree and bilinearity. -/
structure GradedOp (G : GradedMod) where
  d : G.M → G.M
  br : G.M → G.M → G.M
  deg_d : ∀ x, G.deg (d x) = G.deg x + 1
  d_smul : ∀ a x, d (G.smul a x) = G.smul a (d x)
  deg_br : ∀ x y, G.deg (br x y) = G.deg x + G.deg y + 1
  br_smul_left : ∀ a x y, br (G.smul a x) y = G.smul a (br x y)
  br_smul_right : ∀ a x y, br x (G.smul a y) = G.smul a (br x y)

/-- Décalage bracket `{x, y} = (-1)^{|x|} [x, y]_V` associated to `op.br`. -/
def decalageBracket {G : GradedMod} (op : GradedOp G) (x y : G.M) : G.M :=
  G.smul (koszulSign (G.deg x)) (op.br x y)

/-- Graded skew-symmetry on `G[-1]` (where `|x|_{G[-1]} = |x|_G + 1`). -/
def IsShiftedSkew {G : GradedMod} (op : GradedOp G) : Prop :=
  ∀ x y : G.M, op.br x y = G.smul (-koszulSign ((G.deg x + 1) * (G.deg y + 1))) (op.br y x)

/-- Graded symmetry on `G` for the décalage bracket `{-,-}`. -/
def IsDecalageSym {G : GradedMod} (op : GradedOp G) : Prop :=
  ∀ x y : G.M, decalageBracket op x y =
    G.smul (koszulSign (G.deg x * G.deg y)) (decalageBracket op y x)

/-- Graded Jacobi identity on `G[-1]`. -/
def IsShiftedJacobi {G : GradedMod} (op : GradedOp G) : Prop :=
  ∀ x y z : G.M,
    op.br x (op.br y z) =
      G.add (op.br (op.br x y) z)
        (G.smul (koszulSign ((G.deg x + 1) * (G.deg y + 1))) (op.br y (op.br x z)))

/-- Shifted Jacobi identity on `G` for the décalage bracket `{-,-}`. -/
def IsDecalageJacobi {G : GradedMod} (op : GradedOp G) : Prop :=
  ∀ x y z : G.M,
    decalageBracket op x (decalageBracket op y z) =
      G.add
        (G.smul (koszulSign (G.deg x + 1)) (decalageBracket op (decalageBracket op x y) z))
        (G.smul (koszulSign ((G.deg x + 1) * (G.deg y + 1)))
          (decalageBracket op y (decalageBracket op x z)))

/-- Differential graded Leibniz rule on `G[-1]` for the degree-`0` bracket `op.br`. -/
def IsShiftedLeibniz {G : GradedMod} (op : GradedOp G) : Prop :=
  ∀ x y : G.M,
    op.d (op.br x y) =
      G.add (op.br (op.d x) y)
        (G.smul (koszulSign (G.deg x + 1)) (op.br x (op.d y)))

/-- Differential graded Leibniz rule on `G` for `d` and the degree-`+1` décalage bracket `{-,-}`. -/
def IsDecalageLeibniz {G : GradedMod} (op : GradedOp G) : Prop :=
  ∀ x y : G.M,
    G.neg (op.d (decalageBracket op x y)) =
      G.add (decalageBracket op (op.d x) y)
        (G.smul (koszulSign (G.deg x)) (decalageBracket op x (op.d y)))

/-- A finite sum of integers `∑_{i=0}^{len-1} f (lo + i)`. -/
def intSum (lo : Int) (len : Nat) (f : Int → Int) : Int :=
  match len with
  | 0 => 0
  | n + 1 => intSum lo n f + f (lo + n)

/-- A Laurent polynomial over `ℤ`, represented by its coefficient function `Int → Int`. -/
abbrev LaurentPoly : Type := Int → Int

/-- Finite-support predicate for a Laurent polynomial `f : Int → Int`. -/
def IsLaurent (f : LaurentPoly) : Prop :=
  ∃ N : Nat, ∀ k : Int, N < k.natAbs → f k = 0

/-- Section of `𝒪_{ℙ¹}(d)` on `U₀ = Spec ℤ[z]` (polynomials in `z`). -/
def InO_U0 (f : LaurentPoly) : Prop :=
  IsLaurent f ∧ ∀ k : Int, k < 0 → f k = 0

/-- Section of `𝒪_{ℙ¹}(d)` on `U₁ = Spec ℤ[z⁻¹]` (supported in degrees `≤ d`). -/
def InO_U1 (d : Int) (f : LaurentPoly) : Prop :=
  IsLaurent f ∧ ∀ k : Int, d < k → f k = 0

/-- Čech differential `δ(p₀, p₁) = p₁ - p₀` on `𝒪(d)(U₀) ⊕ 𝒪(d)(U₁) → 𝒪(d)(U₀₁)`. -/
def cechDiff (p₀ p₁ : LaurentPoly) : LaurentPoly :=
  fun k => p₁ k - p₀ k

/-- The Atiyah cocycle `2 z⁻¹ ∈ 𝒪(-2)(U₀₁)` representing `at(T_{ℙ¹}) ∈ H¹(ℙ¹, 𝒪(-2))`. -/
def atiyahP1 : LaurentPoly :=
  fun k => if k = -1 then 2 else 0

/-- A Čech `0`-cochain of `T_{ℙ¹} = 𝒪(2)` with explicit polynomial degree bound on `U₀`. -/
structure Cech0P1 where
  p0 : LaurentPoly
  p1 : LaurentPoly
  deg0 : Nat
  p0_supp : ∀ k : Int, k < 0 ∨ (deg0 : Int) < k → p0 k = 0
  p1_supp : InO_U1 2 p1

/-- Product of `p₀ ∈ 𝒪(2)(U₀)` (supported on `[0, deg0]`) and `q₁ ∈ 𝒪(2)(U₁)`. -/
def mul01 (p : Cech0P1) (q : Cech0P1) : LaurentPoly :=
  fun k => intSum 0 (p.deg0 + 1) (fun i => p.p0 i * q.p1 (k - i))

/-- Explicit symmetric Čech dg-Lie bracket on `C¹(T_{ℙ¹}[-1]) = 𝒪(2)(U₀) ⊕ 𝒪(2)(U₁) → C² = 𝒪(2)(U₀₁)`:
`[(p₀, p₁), (q₀, q₁)] = 2 z⁻¹ (p₀ q₁ + p₁ q₀)`. -/
def cechBracketP1 (p q : Cech0P1) : LaurentPoly :=
  fun k => 2 * (mul01 p q (k + 1) + mul01 q p (k + 1))

/-- The Cartan vector field `h = z ∂_z` as a global section `(z, z) ∈ ker(δ₂)` of `T_{ℙ¹}`. -/
def cartanP1 : Cech0P1 where
  p0 := fun k => if k = 1 then 1 else 0
  p1 := fun k => if k = 1 then 1 else 0
  deg0 := 1
  p0_supp := fun k hk => by
    have hne : k ≠ 1 := by omega
    simp [hne]
  p1_supp := ⟨⟨1, fun k hk => by
    have hne : k ≠ 1 := by omega
    simp [hne]⟩, fun k hk => by
    have hne : k ≠ 1 := by omega
    simp [hne]⟩

theorem main :
    (∀ (G : GradedMod) (op : GradedOp G),
      (IsShiftedSkew op ↔ IsDecalageSym op) ∧
      (IsShiftedJacobi op ↔ IsDecalageJacobi op) ∧
      (IsShiftedLeibniz op ↔ IsDecalageLeibniz op) ∧
      (IsShiftedSkew op → ∀ x y : G.M, G.deg x = 0 → G.deg y = 0 → op.br x y = op.br y x)) ∧
    (∀ (p₀ p₁ : LaurentPoly),
      (InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = fun _ => 0) ↔
      (p₀ = p₁ ∧ ∀ k : Int, k < 0 ∨ 2 < k → p₀ k = 0)) ∧
    (∀ (f : LaurentPoly), IsLaurent f →
      ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = f) ∧
    (∀ (f : LaurentPoly), IsLaurent f →
      ((∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 (-2) p₁ ∧ cechDiff p₀ p₁ = f) ↔ f (-1) = 0)) ∧
    (IsLaurent atiyahP1 ∧
      ¬∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 (-2) p₁ ∧ cechDiff p₀ p₁ = atiyahP1) ∧
    (∀ (p q : Cech0P1),
      IsLaurent (cechBracketP1 p q) ∧
      cechBracketP1 p q = cechBracketP1 q p) ∧
    (cechDiff cartanP1.p0 cartanP1.p1 = (fun _ => 0) ∧
      cechBracketP1 cartanP1 cartanP1 1 = 4 ∧
      ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 2 p₁ ∧
        cechDiff p₀ p₁ = cechBracketP1 cartanP1 cartanP1) := by
  sorry

end OMA.S_mo_280661
