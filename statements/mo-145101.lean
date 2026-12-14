import Mathlib.Algebra.Polynomial.Laurent

namespace OMA.S_mo_145101

open LaurentPolynomial

/-- Quantum integer `[m]_q = q^{m-1} + q^{m-3} + ... + q^{-(m-1)}` in `ℚ[q, q⁻¹]`. -/
noncomputable def qInt (m : ℕ) : LaurentPolynomial ℚ :=
  ∑ j : Fin m, T ((m : ℤ) - 1 - 2 * (j.val : ℤ))

/-- Regularity at `q = 0` inside `ℚ[q, q⁻¹]`, i.e., membership in `ℚ[q]`. -/
def IsRegularAtZero (p : LaurentPolynomial ℚ) : Prop :=
  ∀ k : ℤ, k < 0 → p.coeff k = 0

/-- Evaluation at `q = 0` on `ℚ[q, q⁻¹]`, inducing the quotient `L → L / qL`. -/
noncomputable def evalZero (p : LaurentPolynomial ℚ) : ℚ :=
  p.coeff 0

/-! ### Part A: The `(n + 1)`-dimensional evaluation `U'_q(\widehat{\mathfrak{sl}}_2)`-module `V_{x=1}` -/

/-- The `(n + 1)`-dimensional `ℚ[q, q⁻¹]`-module `V_n` underlying `V_{x=1}`. -/
abbrev EvalMod (n : ℕ) := Fin (n + 1) → LaurentPolynomial ℚ

/-- Standard Kashiwara divided-power basis vector `u_k = f_1^{(k)} u_0` of `V_n`. -/
noncomputable def evalBasis (n : ℕ) (k : Fin (n + 1)) : EvalMod n :=
  fun j => if j = k then 1 else 0

/-- Cartan generator `t_1` on `V_{x=1}`: `t_1 u_k = q^{n - 2k} u_k`. -/
noncomputable def evalT1 (n : ℕ) (v : EvalMod n) : EvalMod n :=
  fun k => T ((n : ℤ) - 2 * (k.val : ℤ)) * v k

/-- Cartan generator `t_0 = t_1⁻¹` on `V_{x=1}`: `t_0 u_k = q^{2k - n} u_k`. -/
noncomputable def evalT0 (n : ℕ) (v : EvalMod n) : EvalMod n :=
  fun k => T (2 * (k.val : ℤ) - (n : ℤ)) * v k

/-- Chevalley generator `e_1` on `V_{x=1}`: `e_1 u_k = [n - k + 1]_q u_{k-1}`. -/
noncomputable def evalE1 (n : ℕ) (v : EvalMod n) : EvalMod n :=
  fun k => if h : k.val + 1 < n + 1 then qInt (n - k.val) * v ⟨k.val + 1, h⟩ else 0

/-- Chevalley generator `f_1` on `V_{x=1}`: `f_1 u_k = [k + 1]_q u_{k+1}`. -/
noncomputable def evalF1 (n : ℕ) (v : EvalMod n) : EvalMod n :=
  fun k =>
    if 0 < k.val then
      qInt k.val * v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
    else 0

/-- Affine Chevalley generator `e_0 = f_1` on `V_{x=1}`. -/
noncomputable def evalE0 (n : ℕ) (v : EvalMod n) : EvalMod n := evalF1 n v

/-- Affine Chevalley generator `f_0 = e_1` on `V_{x=1}`. -/
noncomputable def evalF0 (n : ℕ) (v : EvalMod n) : EvalMod n := evalE1 n v

/-- Kashiwara operator `ẽ_1` on `V_{x=1}`: `ẽ_1 u_k = u_{k-1}`. -/
noncomputable def evalKashiwaraE1 (n : ℕ) (v : EvalMod n) : EvalMod n :=
  fun k => if h : k.val + 1 < n + 1 then v ⟨k.val + 1, h⟩ else 0

/-- Kashiwara operator `f̃_1` on `V_{x=1}`: `f̃_1 u_k = u_{k+1}`. -/
noncomputable def evalKashiwaraF1 (n : ℕ) (v : EvalMod n) : EvalMod n :=
  fun k =>
    if 0 < k.val then v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ else 0

/-- Kashiwara operator `ẽ_0` on `V_{x=1}`: `ẽ_0 u_k = u_{k+1}`. -/
noncomputable def evalKashiwaraE0 (n : ℕ) (v : EvalMod n) : EvalMod n := evalKashiwaraF1 n v

/-- Kashiwara operator `f̃_0` on `V_{x=1}`: `f̃_0 u_k = u_{k-1}`. -/
noncomputable def evalKashiwaraF0 (n : ℕ) (v : EvalMod n) : EvalMod n := evalKashiwaraE1 n v

/-- Kashiwara crystal lattice `L` of `V_{x=1}`: the `ℚ[q]`-span of `{u_0, ..., u_n}`. -/
def InEvalLattice (n : ℕ) (v : EvalMod n) : Prop :=
  ∀ k : Fin (n + 1), IsRegularAtZero (v k)

/-- Projection `L → L / qL ≅ ℚ^{n+1}` on `V_{x=1}`. -/
noncomputable def evalModQ (n : ℕ) (v : EvalMod n) : Fin (n + 1) → ℚ :=
  fun k => evalZero (v k)

/-- Crystal basis `B = {b_0, ..., b_n}` in `L / qL`. -/
def evalCrystalBasis (n : ℕ) (k : Fin (n + 1)) : Fin (n + 1) → ℚ :=
  fun j => if j = k then 1 else 0

/-- Crystal raising operator `ẽ_i` on `B = Fin (n + 1)` (`true` = `1`, `false` = `0`). -/
def evalCrystalE (n : ℕ) (i : Bool) (k : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if i then
    if 0 < k.val then some ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ else none
  else
    if h : k.val + 1 < n + 1 then some ⟨k.val + 1, h⟩ else none

/-- Crystal lowering operator `f̃_i` on `B = Fin (n + 1)` (`true` = `1`, `false` = `0`). -/
def evalCrystalF (n : ℕ) (i : Bool) (k : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if i then
    if h : k.val + 1 < n + 1 then some ⟨k.val + 1, h⟩ else none
  else
    if 0 < k.val then some ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ else none

/-- Crystal string length `ε_i(b_k)` on `B = Fin (n + 1)`. -/
def evalEps (n : ℕ) (i : Bool) (k : Fin (n + 1)) : ℕ :=
  if i then k.val else n - k.val

/-- Crystal string length `φ_i(b_k)` on `B = Fin (n + 1)`. -/
def evalPhi (n : ℕ) (i : Bool) (k : Fin (n + 1)) : ℕ :=
  if i then n - k.val else k.val

/-- Weight pairing `⟨h_i, wt(b_k)⟩` on `B = Fin (n + 1)`. -/
def evalWt (n : ℕ) (i : Bool) (k : Fin (n + 1)) : ℤ :=
  if i then (n : ℤ) - 2 * (k.val : ℤ) else 2 * (k.val : ℤ) - (n : ℤ)

/-! ### Part B: The infinite-dimensional affinization `U_q(\widehat{\mathfrak{sl}}_2)`-module `V_x` -/

/-- The infinite-dimensional affinization module `V_x = V_n ⊗ ℚ[q, q⁻¹][x, x⁻¹]`. -/
abbrev AffMod (n : ℕ) := (Fin (n + 1) × ℤ) →₀ LaurentPolynomial ℚ

/-- Standard basis vector `u_{k, m} = u_k ⊗ x^m` of `V_x`. -/
noncomputable def affBasis (n : ℕ) (k : Fin (n + 1)) (m : ℤ) : AffMod n :=
  Finsupp.single (k, m) 1

/-- Cartan generator `t_1` on `V_x`: `t_1 u_{k, m} = q^{n - 2k} u_{k, m}`. -/
noncomputable def affT1 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c => Finsupp.single p (T ((n : ℤ) - 2 * (p.1.val : ℤ)) * c)

/-- Cartan generator `t_0` on `V_x`: `t_0 u_{k, m} = q^{2k - n} u_{k, m}`. -/
noncomputable def affT0 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c => Finsupp.single p (T (2 * (p.1.val : ℤ) - (n : ℤ)) * c)

/-- Degree operator `q^d` on `V_x`: `q^d u_{k, m} = q^m u_{k, m}`. -/
noncomputable def affD (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c => Finsupp.single p (T p.2 * c)

/-- Chevalley generator `e_1` on `V_x`: `e_1 u_{k, m} = [n - k + 1]_q u_{k-1, m}`. -/
noncomputable def affE1 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if 0 < p.1.val then
      Finsupp.single
        (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
        (qInt (n + 1 - p.1.val) * c)
    else 0

/-- Chevalley generator `f_1` on `V_x`: `f_1 u_{k, m} = [k + 1]_q u_{k+1, m}`. -/
noncomputable def affF1 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if h : p.1.val + 1 < n + 1 then
      Finsupp.single (⟨p.1.val + 1, h⟩, p.2) (qInt (p.1.val + 1) * c)
    else 0

/-- Affine Chevalley generator `e_0` on `V_x`: `e_0 u_{k, m} = [k + 1]_q u_{k+1, m+1}`. -/
noncomputable def affE0 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if h : p.1.val + 1 < n + 1 then
      Finsupp.single (⟨p.1.val + 1, h⟩, p.2 + 1) (qInt (p.1.val + 1) * c)
    else 0

/-- Affine Chevalley generator `f_0` on `V_x`: `f_0 u_{k, m} = [n - k + 1]_q u_{k-1, m-1}`. -/
noncomputable def affF0 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if 0 < p.1.val then
      Finsupp.single
        (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1)
        (qInt (n + 1 - p.1.val) * c)
    else 0

/-- Kashiwara operator `ẽ_1` on `V_x`: `ẽ_1 u_{k, m} = u_{k-1, m}`. -/
noncomputable def affKashiwaraE1 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if 0 < p.1.val then
      Finsupp.single (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2) c
    else 0

/-- Kashiwara operator `f̃_1` on `V_x`: `f̃_1 u_{k, m} = u_{k+1, m}`. -/
noncomputable def affKashiwaraF1 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if h : p.1.val + 1 < n + 1 then Finsupp.single (⟨p.1.val + 1, h⟩, p.2) c else 0

/-- Kashiwara operator `ẽ_0` on `V_x`: `ẽ_0 u_{k, m} = u_{k+1, m+1}`. -/
noncomputable def affKashiwaraE0 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if h : p.1.val + 1 < n + 1 then Finsupp.single (⟨p.1.val + 1, h⟩, p.2 + 1) c else 0

/-- Kashiwara operator `f̃_0` on `V_x`: `f̃_0 u_{k, m} = u_{k-1, m-1}`. -/
noncomputable def affKashiwaraF0 (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c =>
    if 0 < p.1.val then
      Finsupp.single
        (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1) c
    else 0

/-- Kashiwara crystal lattice `L_x` of `V_x`: the `ℚ[q]`-span of `{u_{k, m}}`. -/
def InAffLattice (n : ℕ) (v : AffMod n) : Prop :=
  ∀ p : Fin (n + 1) × ℤ, IsRegularAtZero (v p)

/-- Projection `L_x → L_x / qL_x` on `V_x`. -/
noncomputable def affModQ (n : ℕ) (v : AffMod n) : Fin (n + 1) × ℤ → ℚ :=
  fun p => evalZero (v p)

/-- Crystal basis element `b_{k, m}` in `L_x / qL_x`. -/
def affCrystalBasis (n : ℕ) (p : Fin (n + 1) × ℤ) : Fin (n + 1) × ℤ → ℚ :=
  fun r => if r = p then 1 else 0

/-- Affine weight `(⟨h_1, wt⟩, deg)` of `(k, m) ∈ Aff(B)`. -/
def affWt (n : ℕ) (p : Fin (n + 1) × ℤ) : ℤ × ℤ :=
  ((n : ℤ) - 2 * (p.1.val : ℤ), p.2)

/-- Crystal raising operator `ẽ_i` on `Aff(B) = Fin (n + 1) × ℤ`. -/
def affCrystalE (n : ℕ) (i : Bool) (p : Fin (n + 1) × ℤ) : Option (Fin (n + 1) × ℤ) :=
  if i then
    if 0 < p.1.val then
      some (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
    else none
  else
    if h : p.1.val + 1 < n + 1 then some (⟨p.1.val + 1, h⟩, p.2 + 1) else none

/-- Crystal lowering operator `f̃_i` on `Aff(B) = Fin (n + 1) × ℤ`. -/
def affCrystalF (n : ℕ) (i : Bool) (p : Fin (n + 1) × ℤ) : Option (Fin (n + 1) × ℤ) :=
  if i then
    if h : p.1.val + 1 < n + 1 then some (⟨p.1.val + 1, h⟩, p.2) else none
  else
    if 0 < p.1.val then
      some (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1)
    else none

/-- Undirected adjacency in the crystal graph of `Aff(B)`. -/
def AffCrystalAdj (n : ℕ) (p r : Fin (n + 1) × ℤ) : Prop :=
  ∃ i : Bool, affCrystalF n i p = some r ∨ affCrystalF n i r = some p

/-- Main theorem for mo-145101: explicit construction and crystal basis / crystal graph
characterization of the finite-dimensional evaluation `U'_q(\widehat{\mathfrak{sl}}_2)`-module
`V_{x=1}` and the infinite-dimensional affinization `U_q(\widehat{\mathfrak{sl}}_2)`-module `V_x`
associated to the `(n + 1)`-dimensional irreducible `U_q(\mathfrak{sl}_2)`-module `V_n`. -/
theorem main :
    -- 1. V_{x=1} is a U'_q(\widehat{sl}_2)-module (Cartan, commutator, and cubic quantum Serre relations)
    (∀ (n : ℕ) (v : EvalMod n),
      evalT0 n (evalT1 n v) = v ∧
      evalT1 n (evalT0 n v) = v ∧
      evalT1 n (evalE1 n v) = (T 2 : LaurentPolynomial ℚ) • evalE1 n (evalT1 n v) ∧
      evalT1 n (evalF1 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF1 n (evalT1 n v) ∧
      evalT0 n (evalE0 n v) = (T 2 : LaurentPolynomial ℚ) • evalE0 n (evalT0 n v) ∧
      evalT0 n (evalF0 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF0 n (evalT0 n v) ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) =
        evalT1 n v - evalT0 n v ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v)) =
        evalT0 n v - evalT1 n v ∧
      evalE0 n (evalF1 n v) = evalF1 n (evalE0 n v) ∧
      evalE1 n (evalF0 n v) = evalF0 n (evalE1 n v) ∧
      evalE1 n (evalE1 n (evalE1 n (evalE0 n v)))
        - qInt 3 • evalE1 n (evalE1 n (evalE0 n (evalE1 n v)))
        + qInt 3 • evalE1 n (evalE0 n (evalE1 n (evalE1 n v)))
        - evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) = 0 ∧
      evalE0 n (evalE0 n (evalE0 n (evalE1 n v)))
        - qInt 3 • evalE0 n (evalE0 n (evalE1 n (evalE0 n v)))
        + qInt 3 • evalE0 n (evalE1 n (evalE0 n (evalE0 n v)))
        - evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) = 0) ∧
    -- 2. Crystal basis (L, B) of V_{x=1}: lattice preservation, action mod qL, bidirected chain & level-n perfection
    (∀ (n : ℕ),
      (∀ v : EvalMod n, InEvalLattice n v →
        InEvalLattice n (evalKashiwaraE1 n v) ∧
        InEvalLattice n (evalKashiwaraF1 n v) ∧
        InEvalLattice n (evalKashiwaraE0 n v) ∧
        InEvalLattice n (evalKashiwaraF0 n v)) ∧
      (∀ k : Fin (n + 1),
        InEvalLattice n (evalBasis n k) ∧
        evalModQ n (evalBasis n k) = evalCrystalBasis n k ∧
        evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
          (evalCrystalE n true k).elim 0 (evalCrystalBasis n) ∧
        evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
          (evalCrystalF n true k).elim 0 (evalCrystalBasis n) ∧
        evalModQ n (evalKashiwaraE0 n (evalBasis n k)) =
          (evalCrystalE n false k).elim 0 (evalCrystalBasis n) ∧
        evalModQ n (evalKashiwaraF0 n (evalBasis n k)) =
          (evalCrystalF n false k).elim 0 (evalCrystalBasis n)) ∧
      (∀ (i : Bool) (b b' : Fin (n + 1)),
        evalCrystalF n i b = some b' ↔ evalCrystalE n i b' = some b) ∧
      (∀ (b b' : Fin (n + 1)),
        evalCrystalF n false b = some b' ↔ evalCrystalF n true b' = some b) ∧
      (∀ (i : Bool) (b : Fin (n + 1)),
        (evalPhi n i b : ℤ) - (evalEps n i b : ℤ) = evalWt n i b) ∧
      (∀ b : Fin (n + 1),
        evalEps n false b + evalEps n true b = n ∧
        evalPhi n false b + evalPhi n true b = n) ∧
      (∀ a : Fin (n + 1),
        ∃! b : Fin (n + 1), evalEps n false b = n - a.val ∧ evalEps n true b = a.val)) ∧
    -- 3. V_x is an infinite-dimensional U_q(\widehat{sl}_2)-module with 1-dimensional affine weight spaces
    (∀ (n : ℕ),
      (∀ v : AffMod n,
        affT0 n (affT1 n v) = v ∧
        affT1 n (affT0 n v) = v ∧
        affD n (affE1 n v) = affE1 n (affD n v) ∧
        affD n (affF1 n v) = affF1 n (affD n v) ∧
        affD n (affE0 n v) = (T 1 : LaurentPolynomial ℚ) • affE0 n (affD n v) ∧
        affD n (affF0 n v) = (T (-1) : LaurentPolynomial ℚ) • affF0 n (affD n v) ∧
        (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affF1 n v) - affF1 n (affE1 n v)) =
          affT1 n v - affT0 n v ∧
        (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE0 n (affF0 n v) - affF0 n (affE0 n v)) =
          affT0 n v - affT1 n v ∧
        affE0 n (affF1 n v) = affF1 n (affE0 n v) ∧
        affE1 n (affF0 n v) = affF0 n (affE1 n v) ∧
        affE1 n (affE1 n (affE1 n (affE0 n v)))
          - qInt 3 • affE1 n (affE1 n (affE0 n (affE1 n v)))
          + qInt 3 • affE1 n (affE0 n (affE1 n (affE1 n v)))
          - affE0 n (affE1 n (affE1 n (affE1 n v))) = 0 ∧
        affE0 n (affE0 n (affE0 n (affE1 n v)))
          - qInt 3 • affE0 n (affE0 n (affE1 n (affE0 n v)))
          + qInt 3 • affE0 n (affE1 n (affE0 n (affE0 n v)))
          - affE1 n (affE0 n (affE0 n (affE0 n v))) = 0) ∧
      -- V_x is infinite-dimensional over ℚ[q, q⁻¹]: no finite family spans V_x
      (∀ S : Finset (AffMod n), ∃ w : AffMod n,
        ∀ c : S → LaurentPolynomial ℚ, ∑ s : S, c s • (s : AffMod n) ≠ w) ∧
      -- Yet every affine weight space (t_1 = q^μ, q^d = q^m) is at most 1-dimensional
      (∀ (μ m : ℤ) (v : AffMod n),
        affT1 n v = (T μ : LaurentPolynomial ℚ) • v → affD n v = (T m : LaurentPolynomial ℚ) • v →
        (∃ k : Fin (n + 1), (n : ℤ) - 2 * (k.val : ℤ) = μ ∧
          v = (v (k, m)) • affBasis n k m) ∨ v = 0)) ∧
    -- 4. Crystal basis (L_x, Aff(B)) of V_x: lattice preservation, crystal graph, Z-covering & connectivity
    (∀ (n : ℕ),
      (∀ v : AffMod n, InAffLattice n v →
        InAffLattice n (affKashiwaraE1 n v) ∧
        InAffLattice n (affKashiwaraF1 n v) ∧
        InAffLattice n (affKashiwaraE0 n v) ∧
        InAffLattice n (affKashiwaraF0 n v)) ∧
      (∀ p : Fin (n + 1) × ℤ,
        InAffLattice n (affBasis n p.1 p.2) ∧
        affModQ n (affBasis n p.1 p.2) = affCrystalBasis n p ∧
        affModQ n (affKashiwaraE1 n (affBasis n p.1 p.2)) =
          (affCrystalE n true p).elim 0 (affCrystalBasis n) ∧
        affModQ n (affKashiwaraF1 n (affBasis n p.1 p.2)) =
          (affCrystalF n true p).elim 0 (affCrystalBasis n) ∧
        affModQ n (affKashiwaraE0 n (affBasis n p.1 p.2)) =
          (affCrystalE n false p).elim 0 (affCrystalBasis n) ∧
        affModQ n (affKashiwaraF0 n (affBasis n p.1 p.2)) =
          (affCrystalF n false p).elim 0 (affCrystalBasis n)) ∧
      (∀ (i : Bool) (p r : Fin (n + 1) × ℤ),
        affCrystalF n i p = some r ↔ affCrystalE n i r = some p) ∧
      (∀ (p r : Fin (n + 1) × ℤ),
        affCrystalF n true p = some r →
          affWt n r = ((affWt n p).1 - 2, (affWt n p).2)) ∧
      (∀ (p r : Fin (n + 1) × ℤ),
        affCrystalF n false p = some r →
          affWt n r = ((affWt n p).1 + 2, (affWt n p).2 - 1)) ∧
      (∀ (i : Bool) (p : Fin (n + 1) × ℤ),
        (affCrystalF n i p).map Prod.fst = evalCrystalF n i p.1 ∧
        (affCrystalE n i p).map Prod.fst = evalCrystalE n i p.1) ∧
      ((∀ p r : Fin (n + 1) × ℤ, Relation.ReflTransGen (AffCrystalAdj n) p r) ↔ 1 ≤ n)) := by
  sorry

end OMA.S_mo_145101
