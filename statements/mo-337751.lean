import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# MathOverflow 337751: Characterize an element of `SL_n(ℤ)`

For `n ≥ 2`, consider the elementary matrix `e_{1,n}(m) = I_n + m E_{1,n} ∈ SL_n(ℤ)`
(indexed by `0` and `n - 1` in `Fin n`). In the theory of Chevalley groups over `ℤ`,
`e_{1,n}(1)` is the **highest-root unipotent generator** `x_θ(1)`, which admits intrinsic
group-theoretic and root-system characterizations that transfer directly to arbitrary
split Chevalley groups `G(ℤ)`:

1. **Center of the maximal unipotent subgroup**: Letting `U_n(ℤ) ⊆ SL_n(ℤ)` denote the
   upper-unitriangular subgroup, an element `A ∈ U_n(ℤ)` belongs to the center `Z(U_n(ℤ))`
   if and only if `A = e_{1,n}(m)` for some `m : ℤ`.
2. **Unique generators of `Z(U_n(ℤ))`**: The map `m ↦ e_{1,n}(m)` is an injective group
   homomorphism `(ℤ, +) → SL_n(ℤ)`, and an element `A ∈ Z(U_n(ℤ))` generates `Z(U_n(ℤ))`
   (i.e. every element of `Z(U_n(ℤ))` is an integer power of `A`) if and only if
   `A = e_{1,n}(1)` or `A = e_{1,n}(-1)`.
3. **Chevalley commutator & highest-root Weyl reflection**:
   - For `n ≥ 3` and every `0 < k < n - 1`, `[e_{1,k}(1), e_{k,n}(m)] = e_{1,n}(m)`.
   - The highest-root Weyl element `w_θ = e_{1,n}(1) e_{n,1}(-1) e_{1,n}(1) ∈ SL_n(ℤ)`
     satisfies `w_θ e_{1,n}(m) w_θ⁻¹ = e_{n,1}(-m)` and `w_θ^4 = 1`.
4. **Bruhat big-cell compatibility**: Right multiplication by `e_{1,n}(m)` preserves the
   integral Bruhat big cell `U_n^-(ℤ) · T_n(ℤ) · U_n(ℤ)`.
5. **Root-system characterization**: In the type `A_{n-1}` positive root system
   `Φ^+ = {(i, j) : Fin n × Fin n | i < j}`, `(0, n - 1)` is the unique highest positive
   root (admitting no positive root sum in `Φ^+`, and uniquely maximizing height `j - i`).
-/

namespace OMA.S_mo_337751

open Matrix

/-- Elementary transvection matrix `I_n + m E_{p,q}` for `p ≠ q` in `Matrix (Fin n) (Fin n) ℤ`. -/
def elemMat {n : ℕ} (p q : Fin n) (m : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  1 + Matrix.single p q m

/-- The elementary matrix `e_{p,q}(m) ∈ SL_n(ℤ)` for `p ≠ q`. -/
def elemSL {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (m : ℤ) : SpecialLinearGroup (Fin n) ℤ :=
  ⟨elemMat p q m, by
    classical
    have hdet : (1 + Matrix.single p q m).det = 1 := by
      have h1 : (Matrix.transvection p q m).det = 1 := Matrix.det_transvection_of_ne p q hpq m
      simpa [Matrix.transvection] using h1
    exact hdet⟩

/-- The distinguished corner element `e_{1,n}(m) ∈ SL_n(ℤ)` (for `n ≥ 2`). -/
def cornerSL {n : ℕ} (hn : 2 ≤ n) (m : ℤ) : SpecialLinearGroup (Fin n) ℤ :=
  elemSL ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by
    intro h
    have : 0 = n - 1 := congrArg Fin.val h
    omega) m

/-- The opposite corner element `e_{n,1}(m) ∈ SL_n(ℤ)` (for `n ≥ 2`). -/
def oppCornerSL {n : ℕ} (hn : 2 ≤ n) (m : ℤ) : SpecialLinearGroup (Fin n) ℤ :=
  elemSL ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by
    intro h
    have : n - 1 = 0 := congrArg Fin.val h
    omega) m

/-- Upper-unitriangular predicate on `SL_n(ℤ)` (the maximal unipotent subgroup `U_n(ℤ)`). -/
def IsUpperUni {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, A.1 i i = 1) ∧ (∀ i j : Fin n, j < i → A.1 i j = 0)

/-- Lower-unitriangular predicate on `SL_n(ℤ)` (the opposite unipotent subgroup `U_n^-(ℤ)`). -/
def IsLowerUni {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, A.1 i i = 1) ∧ (∀ i j : Fin n, i < j → A.1 i j = 0)

/-- Diagonal torus predicate on `SL_n(ℤ)` (`T_n(ℤ)`). -/
def IsDiagSL {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, i ≠ j → A.1 i j = 0

/-- Centrality in the maximal unipotent subgroup `U_n(ℤ)`. -/
def InCenterU {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  IsUpperUni A ∧ ∀ B : SpecialLinearGroup (Fin n) ℤ, IsUpperUni B → A * B = B * A

/-- The integral Bruhat big cell `U_n^-(ℤ) · T_n(ℤ) · U_n(ℤ) ⊆ SL_n(ℤ)`. -/
def InBruhatBigCell {n : ℕ} (g : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  ∃ L D U : SpecialLinearGroup (Fin n) ℤ,
    IsLowerUni L ∧ IsDiagSL D ∧ IsUpperUni U ∧ g = L * D * U

/-- The highest-root Weyl element `w_θ = e_{1,n}(1) e_{n,1}(-1) e_{1,n}(1) ∈ SL_n(ℤ)`. -/
def weylTheta {n : ℕ} (hn : 2 ≤ n) : SpecialLinearGroup (Fin n) ℤ :=
  cornerSL hn 1 * oppCornerSL hn (-1) * cornerSL hn 1

/-- Highest positive root predicate in the type `A_{n-1}` root system
`Φ^+ = {(i, j) | i < j}`: `(i, j)` cannot be extended by any positive root. -/
def IsHighestPosRoot {n : ℕ} (i j : Fin n) : Prop :=
  i < j ∧ (∀ k : Fin n, ¬ (j < k)) ∧ (∀ k : Fin n, ¬ (k < i))

/-- Complete Chevalley-theoretic characterization of `e_{1,n}(1)` in `SL_n(ℤ)` (MO 337751):
1. `Z(U_n(ℤ)) = { e_{1,n}(m) | m ∈ ℤ }` for every `n ≥ 2`.
2. `m ↦ e_{1,n}(m)` is an injective additive-to-multiplicative homomorphism, and an element
   `A ∈ Z(U_n(ℤ))` generates `Z(U_n(ℤ))` iff `A = e_{1,n}(1)` or `A = e_{1,n}(-1)`.
3. Chevalley commutator `[e_{1,k}(1), e_{k,n}(m)] = e_{1,n}(m)` for all `0 < k < n - 1`,
   and the Weyl element `w_θ` conjugates `e_{1,n}(m)` to `e_{n,1}(-m)` with `w_θ^4 = 1`.
4. Right multiplication by `e_{1,n}(m)` preserves the integral Bruhat big cell.
5. `(0, n - 1)` is the unique highest positive root in `Φ^+_{A_{n-1}}`. -/
theorem main :
    (∀ (n : ℕ) (hn : 2 ≤ n) (A : SpecialLinearGroup (Fin n) ℤ),
      InCenterU A ↔ ∃ m : ℤ, A = cornerSL hn m) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      cornerSL hn 0 = 1 ∧
      (∀ m k : ℤ, cornerSL hn m * cornerSL hn k = cornerSL hn (m + k)) ∧
      Function.Injective (cornerSL hn) ∧
      (∀ A : SpecialLinearGroup (Fin n) ℤ,
        (InCenterU A ∧ ∀ B : SpecialLinearGroup (Fin n) ℤ, InCenterU B → ∃ k : ℤ, B = A ^ k) ↔
          (A = cornerSL hn 1 ∨ A = cornerSL hn (-1)))) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (k : Fin n) (hk0 : 0 < k.val) (hkn : k.val < n - 1) (m : ℤ),
      let e1k := elemSL ⟨0, by omega⟩ k (by intro h; have h' : 0 = k.val := congrArg Fin.val h; omega) 1
      let ekn := elemSL k ⟨n - 1, by omega⟩ (by intro h; have h' : k.val = n - 1 := congrArg Fin.val h; omega) m
      e1k * ekn * e1k⁻¹ * ekn⁻¹ = cornerSL (by omega) m) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ m : ℤ, weylTheta hn * cornerSL hn m * (weylTheta hn)⁻¹ = oppCornerSL hn (-m)) ∧
      (weylTheta hn) ^ (4 : ℕ) = 1) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (g : SpecialLinearGroup (Fin n) ℤ) (m : ℤ),
      InBruhatBigCell g → InBruhatBigCell (g * cornerSL hn m)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (i j : Fin n),
      IsHighestPosRoot i j ↔ i = ⟨0, by omega⟩ ∧ j = ⟨n - 1, by omega⟩) := by
  sorry

end OMA.S_mo_337751
