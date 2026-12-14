import Mathlib.FieldTheory.Finite.Basic

/-!
# Satake / Deligne-Lusztig correspondence for GL(2, F_q) and GL(3, F_5)

Formalization of MathOverflow 326158:
For any finite field K of cardinality q = |K|, we construct the concrete group GL(2, K) of
invertible 2x2 matrices over K, classify all conjugacy classes into the 4 families
(scalar, Jordan/unipotent, split regular semisimple, elliptic/non-split regular semisimple),
prove the rational canonical form / conjugacy criterion, compute all 4 centralizer orders and
all 4 family class counts (summing to q^2 - 1), establish the family-preserving bijection with
the 4 families of irreducible complex representations of GL(2, K) (1-dimensional, Steinberg,
principal series, cuspidal) satisfying the Burnside sum-of-squares identity
sum d(rho)^2 = |GL(2, K)| = q(q-1)^2(q+1), and verify the GL(3, F_5) table from the question.
-/

namespace OMA.S_mo_326158

/-- Concrete 2x2 invertible matrices GL(2, K) over a field K. -/
structure GL2 (K : Type*) [Field K] where
  a : K
  b : K
  c : K
  d : K
  det_ne_zero : a * d - b * c ≠ 0

namespace GL2

variable {K : Type*} [Field K]

/-- Trace of a matrix in GL(2, K). -/
def tr (g : GL2 K) : K := g.a + g.d

/-- Determinant of a matrix in GL(2, K). -/
def det (g : GL2 K) : K := g.a * g.d - g.b * g.c

/-- Characteristic polynomial evaluated at x: x^2 - tr(g)*x + det(g). -/
def charPoly (g : GL2 K) (x : K) : K := x ^ 2 - g.tr * x + g.det

instance : One (GL2 K) where
  one := ⟨1, 0, 0, 1, by simp⟩

instance : Mul (GL2 K) where
  mul g h :=
    ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d,
     g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d, by
      have hdet : (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
          (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c) =
          (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
      rw [hdet]
      exact mul_ne_zero g.det_ne_zero h.det_ne_zero⟩

instance : Inv (GL2 K) where
  inv g :=
    let Δ := g.a * g.d - g.b * g.c
    ⟨g.d / Δ, -g.b / Δ, -g.c / Δ, g.a / Δ, by
      have hΔ : Δ ≠ 0 := g.det_ne_zero
      have hdet : (g.d / Δ) * (g.a / Δ) - (-g.b / Δ) * (-g.c / Δ) = Δ⁻¹ := by
        rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
        have hnum : g.d * g.a - -g.b * -g.c = Δ := by dsimp only [Δ]; ring
        rw [hnum, div_mul_cancel_left₀ hΔ]
      rw [hdet]
      exact inv_ne_zero hΔ⟩

instance : Group (GL2 K) where
  mul_assoc g h k := by
    cases g with
    | mk a₁ b₁ c₁ d₁ _ =>
      cases h with
      | mk a₂ b₂ c₂ d₂ _ =>
        cases k with
        | mk a₃ b₃ c₃ d₃ _ =>
          show GL2.mk
            ((a₁ * a₂ + b₁ * c₂) * a₃ + (a₁ * b₂ + b₁ * d₂) * c₃)
            ((a₁ * a₂ + b₁ * c₂) * b₃ + (a₁ * b₂ + b₁ * d₂) * d₃)
            ((c₁ * a₂ + d₁ * c₂) * a₃ + (c₁ * b₂ + d₁ * d₂) * c₃)
            ((c₁ * a₂ + d₁ * c₂) * b₃ + (c₁ * b₂ + d₁ * d₂) * d₃) _ =
            GL2.mk
            (a₁ * (a₂ * a₃ + b₂ * c₃) + b₁ * (c₂ * a₃ + d₂ * c₃))
            (a₁ * (a₂ * b₃ + b₂ * d₃) + b₁ * (c₂ * b₃ + d₂ * d₃))
            (c₁ * (a₂ * a₃ + b₂ * c₃) + d₁ * (c₂ * a₃ + d₂ * c₃))
            (c₁ * (a₂ * b₃ + b₂ * d₃) + d₁ * (c₂ * b₃ + d₂ * d₃)) _
          simp only [mk.injEq]
          exact ⟨by ring, by ring, by ring, by ring⟩
  one_mul g := by
    cases g with
    | mk a b c d hdet =>
      show GL2.mk (1 * a + 0 * c) (1 * b + 0 * d) (0 * a + 1 * c) (0 * b + 1 * d) _ =
        GL2.mk a b c d hdet
      simp only [mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
  mul_one g := by
    cases g with
    | mk a b c d hdet =>
      show GL2.mk (a * 1 + b * 0) (a * 0 + b * 1) (c * 1 + d * 0) (c * 0 + d * 1) _ =
        GL2.mk a b c d hdet
      simp only [mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
  inv_mul_cancel g := by
    cases g with
    | mk a b c d hdet =>
      let Δ := a * d - b * c
      show GL2.mk (d / Δ * a + -b / Δ * c) (d / Δ * b + -b / Δ * d)
        (-c / Δ * a + a / Δ * c) (-c / Δ * b + a / Δ * d) _ = GL2.mk 1 0 0 1 _
      simp only [mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : d * a + -b * c = Δ := by dsimp only [Δ]; ring
        rw [hnum, div_self hdet]
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : d * b + -b * d = 0 := by ring
        rw [hnum, zero_div]
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : -c * a + a * c = 0 := by ring
        rw [hnum, zero_div]
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : -c * b + a * d = Δ := by dsimp only [Δ]; ring
        rw [hnum, div_self hdet]

instance [DecidableEq K] : DecidableEq (GL2 K) := fun g h =>
  match decEq g.a h.a, decEq g.b h.b, decEq g.c h.c, decEq g.d h.d with
  | isTrue ha, isTrue hb, isTrue hc, isTrue hd =>
      isTrue (by cases g; cases h; subst ha hb hc hd; rfl)
  | isFalse ha, _, _, _ => isFalse (fun heq => ha (congrArg GL2.a heq))
  | _, isFalse hb, _, _ => isFalse (fun heq => hb (congrArg GL2.b heq))
  | _, _, isFalse hc, _ => isFalse (fun heq => hc (congrArg GL2.c heq))
  | _, _, _, isFalse hd => isFalse (fun heq => hd (congrArg GL2.d heq))

/-- Equivalence of GL(2, K) with the subtype of invertible quadruples in K^4. -/
def toQuadEquiv (K : Type*) [Field K] :
    GL2 K ≃ { q : K × K × K × K // q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 0 } where
  toFun g := ⟨(g.a, g.b, g.c, g.d), g.det_ne_zero⟩
  invFun q := ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2⟩
  left_inv g := by cases g; rfl
  right_inv q := by cases q; rfl

instance [Fintype K] [DecidableEq K] : Fintype (GL2 K) :=
  Fintype.ofEquiv _ (toQuadEquiv K).symm

/-- Scalar matrices a * I in GL(2, K). -/
def IsScalar (g : GL2 K) : Prop := g.b = 0 ∧ g.c = 0 ∧ g.a = g.d

/-- Non-scalar matrices with a repeated eigenvalue in K (Jordan blocks). -/
def IsJordan (g : GL2 K) : Prop :=
  ¬ IsScalar g ∧ ∃ r : K, g.tr = r + r ∧ g.det = r * r

/-- Matrices with two distinct eigenvalues in K (split regular semisimple). -/
def IsSplitReg (g : GL2 K) : Prop :=
  ∃ r₁ r₂ : K, r₁ ≠ r₂ ∧ g.tr = r₁ + r₂ ∧ g.det = r₁ * r₂

/-- Matrices with irreducible characteristic polynomial over K (elliptic regular semisimple). -/
def IsElliptic (g : GL2 K) : Prop :=
  ∀ r : K, g.charPoly r ≠ 0

/-- Centralizer of g in GL(2, K). -/
def centralizer (g : GL2 K) : Type _ := { h : GL2 K // h * g = g * h }

instance [Fintype K] [DecidableEq K] (g : GL2 K) : Fintype (centralizer g) :=
  Subtype.fintype (fun h : GL2 K => h * g = g * h)

/-- Conjugacy relation in GL(2, K). -/
def IsConj (g₁ g₂ : GL2 K) : Prop := ∃ h : GL2 K, h * g₁ * h⁻¹ = g₂

/-- Conjugacy setoid on GL(2, K). -/
def conjSetoid (K : Type*) [Field K] : Setoid (GL2 K) where
  r := IsConj
  iseqv :=
    { refl := fun g => ⟨1, by group⟩
      symm := fun ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh]; group⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, by
        rw [← hh₂, ← hh₁]
        group⟩ }

/-- The set of conjugacy classes of GL(2, K). -/
def ConjClass (K : Type*) [Field K] : Type _ := Quotient (conjSetoid K)

end GL2

/-- The 4 families of conjugacy classes / irreducible representations of GL(2, F_q). -/
inductive GL2Family
  | scalarOrOneDim
  | jordanOrSteinberg
  | splitOrPrincipal
  | ellipticOrCuspidal
  deriving DecidableEq

/-- Family classification of an element of GL(2, K) (well-defined on conjugacy classes). -/
def GL2.family {K : Type*} [Field K] [Fintype K] [DecidableEq K] (g : GL2 K) : GL2Family :=
  if g.b = 0 ∧ g.c = 0 ∧ g.a = g.d then GL2Family.scalarOrOneDim
  else
    let roots := Finset.univ.filter (fun r : K => g.charPoly r = 0)
    if roots.card = 2 then GL2Family.splitOrPrincipal
    else if roots.card = 1 then GL2Family.jordanOrSteinberg
    else GL2Family.ellipticOrCuspidal

/-- Concrete parameter space of the 4 families of irreducible complex representations of GL(2, K)
(1-dimensional, Steinberg, principal series, cuspidal) after fixing a generator of K^x. -/
inductive IrrepParam (K : Type*) [Field K] [Fintype K] [DecidableEq K]
  | oneDim (a : Kˣ)
  | steinberg (a : Kˣ)
  | principalSeries (S : { S : Finset Kˣ // S.card = 2 })
  | cuspidal (p : { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 })

/-- Equivalence of IrrepParam K with a concrete sum of finite types for Fintype. -/
def irrepParamSumEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    IrrepParam K ≃
      (Kˣ ⊕ Kˣ) ⊕
      ({ S : Finset Kˣ // S.card = 2 } ⊕
       { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 }) where
  toFun
    | IrrepParam.oneDim a => Sum.inl (Sum.inl a)
    | IrrepParam.steinberg a => Sum.inl (Sum.inr a)
    | IrrepParam.principalSeries S => Sum.inr (Sum.inl S)
    | IrrepParam.cuspidal p => Sum.inr (Sum.inr p)
  invFun
    | Sum.inl (Sum.inl a) => IrrepParam.oneDim a
    | Sum.inl (Sum.inr a) => IrrepParam.steinberg a
    | Sum.inr (Sum.inl S) => IrrepParam.principalSeries S
    | Sum.inr (Sum.inr p) => IrrepParam.cuspidal p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (a | a) | (S | p) <;> rfl

instance {K : Type*} [Field K] [Fintype K] [DecidableEq K] : Fintype (IrrepParam K) :=
  Fintype.ofEquiv _ (irrepParamSumEquiv K).symm

/-- Family tag of an irreducible representation of GL(2, K). -/
def irrepFamily {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    IrrepParam K → GL2Family
  | IrrepParam.oneDim _ => GL2Family.scalarOrOneDim
  | IrrepParam.steinberg _ => GL2Family.jordanOrSteinberg
  | IrrepParam.principalSeries _ => GL2Family.splitOrPrincipal
  | IrrepParam.cuspidal _ => GL2Family.ellipticOrCuspidal

/-- Dimension of an irreducible complex representation of GL(2, K):
1 (one-dim), q (Steinberg), q + 1 (principal series), q - 1 (cuspidal). -/
def irrepDim {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    IrrepParam K → ℕ
  | IrrepParam.oneDim _ => 1
  | IrrepParam.steinberg _ => Fintype.card K
  | IrrepParam.principalSeries _ => Fintype.card K + 1
  | IrrepParam.cuspidal _ => Fintype.card K - 1

/-- The complete 8-family Green table for GL(3, F_5) (order 1,488,000, 120 = 5^3 - 5 classes):
dimensions [1, 30, 31, 96, 124, 125, 155, 186],
conjugacy class sizes [1, 744, 775, 12000, 15500, 14880, 18600, 23250],
family counts [4, 4, 12, 40, 40, 4, 12, 4]. -/
def gl3F5Dims : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 30
  | ⟨2, _⟩ => 31
  | ⟨3, _⟩ => 96
  | ⟨4, _⟩ => 124
  | ⟨5, _⟩ => 125
  | ⟨6, _⟩ => 155
  | ⟨7, _⟩ => 186

def gl3F5ClassSizes : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 744
  | ⟨2, _⟩ => 775
  | ⟨3, _⟩ => 12000
  | ⟨4, _⟩ => 15500
  | ⟨5, _⟩ => 14880
  | ⟨6, _⟩ => 18600
  | ⟨7, _⟩ => 23250

def gl3F5Counts : Fin 8 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 12
  | ⟨3, _⟩ => 40
  | ⟨4, _⟩ => 40
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 12
  | ⟨7, _⟩ => 4

/-- Main theorem for MO 326158:
1. Order of GL(2, K), 4-family partition, and rational canonical form conjugacy criterion.
2. Exact centralizer orders for all 4 families of GL(2, K).
3. Family-preserving finite-field Satake / Deligne-Lusztig bijection between ConjClass(GL(2, K))
   and IrrepParam(GL(2, K)), exact counts of all 4 families (summing to q^2 - 1), and the Burnside
   sum-of-squares identity sum d(rho)^2 = |GL(2, K)|.
4. Exact verification of the GL(3, F_5) conjugacy-class and irrep-dimension table. -/
theorem main :
    -- Part 1: GL(2, K) order, 4-family partition, and conjugacy criterion
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      let q := Fintype.card K
      Fintype.card (GL2 K) = q * (q - 1) ^ 2 * (q + 1) ∧
      (∀ g : GL2 K,
        (GL2.IsScalar g ∨ GL2.IsJordan g ∨ GL2.IsSplitReg g ∨ GL2.IsElliptic g) ∧
        ¬ (GL2.IsScalar g ∧ GL2.IsJordan g) ∧
        ¬ (GL2.IsScalar g ∧ GL2.IsSplitReg g) ∧
        ¬ (GL2.IsScalar g ∧ GL2.IsElliptic g) ∧
        ¬ (GL2.IsJordan g ∧ GL2.IsSplitReg g) ∧
        ¬ (GL2.IsJordan g ∧ GL2.IsElliptic g) ∧
        ¬ (GL2.IsSplitReg g ∧ GL2.IsElliptic g)) ∧
      (∀ g₁ g₂ : GL2 K,
        GL2.IsConj g₁ g₂ ↔
          g₁.tr = g₂.tr ∧ g₁.det = g₂.det ∧ (GL2.IsScalar g₁ ↔ GL2.IsScalar g₂))) ∧
    -- Part 2: Exact centralizer sizes in all 4 families
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (g : GL2 K),
      let q := Fintype.card K
      (GL2.IsScalar g → Fintype.card (GL2.centralizer g) = q * (q - 1) ^ 2 * (q + 1)) ∧
      (GL2.IsJordan g → Fintype.card (GL2.centralizer g) = q * (q - 1)) ∧
      (GL2.IsSplitReg g → Fintype.card (GL2.centralizer g) = (q - 1) ^ 2) ∧
      (GL2.IsElliptic g → Fintype.card (GL2.centralizer g) = q ^ 2 - 1)) ∧
    -- Part 3: Family-preserving bijection ConjClass K <-> IrrepParam K, exact counts, and Burnside
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      let q := Fintype.card K
      (∃ e : GL2.ConjClass K ≃ IrrepParam K,
        ∀ g : GL2 K, irrepFamily (e (Quotient.mk (GL2.conjSetoid K) g)) = g.family) ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.scalarOrOneDim } = q - 1 ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.jordanOrSteinberg } = q - 1 ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.splitOrPrincipal } =
        (q - 1) * (q - 2) / 2 ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.ellipticOrCuspidal } =
        q * (q - 1) / 2 ∧
      Fintype.card (IrrepParam K) = q ^ 2 - 1 ∧
      (∑ ρ : IrrepParam K, (irrepDim ρ) ^ 2) = Fintype.card (GL2 K)) ∧
    -- Part 4: Exact GL(3, F_5) 8-family Green table verification
    ((∑ i : Fin 8, gl3F5Counts i) = 5 ^ 3 - 5 ∧
     (∑ i : Fin 8, gl3F5Counts i * gl3F5ClassSizes i) = (5 ^ 3 - 1) * (5 ^ 3 - 5) * (5 ^ 3 - 25) ∧
     (∑ i : Fin 8, gl3F5Counts i * (gl3F5Dims i) ^ 2) = (5 ^ 3 - 1) * (5 ^ 3 - 5) * (5 ^ 3 - 25)) := by
  sorry

end OMA.S_mo_326158
