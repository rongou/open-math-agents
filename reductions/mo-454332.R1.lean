import OMAStatements.S_mo_454332
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_454332_R1

open OMA.S_mo_454332 (PairwiseNonCollinear evalPoints evalPowers)
open MvPolynomial
open scoped BigOperators

/-- Nonzero degree-`p` monomials with distinct exponents are independent after
any positive power. There is no characteristic restriction in this case. -/
def H1 : Prop :=
  ∀ (K : Type 0) [Field K] (n q p : ℕ)
    (P : Fin q → MvPolynomial (Fin n) K)
    (d : Fin q → (Fin n →₀ ℕ)) (a : Fin q → K),
    (∀ i, (P i).IsHomogeneous p) → Function.Injective d →
    (∀ i, a i ≠ 0) → (∀ i, P i = monomial (d i) (a i)) →
    ∀ m : ℕ, 1 ≤ m → LinearIndependent K (fun i : Fin q => (P i) ^ m)

/-- The remaining power problem: at least one family member is not a scalar
multiple of a monomial. Only eventual independence is needed. -/
def H2 : Prop :=
  ∀ (K : Type 0) [Field K] [CharZero K] (n q p : ℕ)
    (P : Fin q → MvPolynomial (Fin n) K),
    1 ≤ p → (∀ i, (P i).IsHomogeneous p) → PairwiseNonCollinear K P →
    (∃ i, ∀ (d : Fin n →₀ ℕ) (a : K), P i ≠ monomial d a) →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → LinearIndependent K (fun i : Fin q => (P i) ^ m)

/-- The classical interpolation remainder, asking only for the coordinate
separators at the single degree `q - 1`. -/
def H3 : Prop :=
  ∀ (K : Type 0) [Field K] (n q : ℕ) (x : Fin q → Fin n → K),
    PairwiseNonCollinear K x → ∀ i : Fin q,
    ∃ f : homogeneousSubmodule (Fin n) K (q - 1),
      ∀ j : Fin q, eval (x j) f.1 = if j = i then 1 else 0

/-- Read the coefficient at the exponent of each powered monomial. -/
theorem monomial_case : H1 := by
  classical
  intro K _ n q p P d a _hP hd ha hmon m hm
  have hdm : Function.Injective (fun i : Fin q => m • d i) := by
    intro i j hij
    apply hd
    apply Finsupp.ext
    intro k
    have hk := congrArg (fun e : Fin n →₀ ℕ => e k) hij
    rw [Finsupp.nsmul_apply, Finsupp.nsmul_apply, nsmul_eq_mul, nsmul_eq_mul] at hk
    exact Nat.eq_of_mul_eq_mul_left hm hk
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hcoeff := congrArg (coeff (m • d i)) hc
  simp only [coeff_sum, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · rw [coeff_smul, hmon i, monomial_pow, coeff_monomial, if_pos rfl, smul_eq_mul] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero m (ha i))
  · intro j _ hji
    rw [coeff_smul, hmon j, monomial_pow, coeff_monomial, if_neg (fun h => hji (hdm h)), smul_zero]
  · simp

/-- On an independent family, prescribe arbitrary values by taking a linear
left inverse of the map that sends the standard vectors to the powers. -/
private theorem surjective_of_independent {K : Type 0} [Field K] {n q p : ℕ}
    (P : Fin q → MvPolynomial (Fin n) K) (hP : ∀ i, (P i).IsHomogeneous p) (m : ℕ)
    (h : LinearIndependent K (fun i : Fin q => (P i) ^ m)) :
    Function.Surjective (evalPowers P hP m) := by
  let W := homogeneousSubmodule (Fin n) K (p * m)
  let v (i : Fin q) : W := ⟨(P i) ^ m, (hP i).pow m⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp W.subtype h
  let A := Fintype.linearCombination K v
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  intro y
  refine ⟨(Fintype.linearCombination K y).comp B, ?_⟩
  funext i
  have hAv : A (Pi.single i (1 : K)) = v i := by
    simp [A, Fintype.linearCombination_apply_single]
  have hBv : B (v i) = Pi.single i (1 : K) := by
    rw [← hAv]
    exact LinearMap.congr_fun hB _
  change Fintype.linearCombination K y (B (v i)) = y i
  rw [hBv, Fintype.linearCombination_apply_single, one_smul]

/-- Raise the degree of a separator by multiplying by a normalized coordinate
power, which is one at its distinguished point. Sum the resulting separators
with the prescribed values as weights. -/
private theorem interpolate_from_separators (h3 : H3) {K : Type 0} [Field K]
    {n q m : ℕ} (x : Fin q → Fin n → K) (hx : PairwiseNonCollinear K x) (hm : q - 1 ≤ m) :
    Function.Surjective (evalPoints x m) := by
  classical
  have hsep (i : Fin q) : ∃ g : homogeneousSubmodule (Fin n) K m,
      ∀ j : Fin q, evalPoints x m g j = if j = i then 1 else 0 := by
    obtain ⟨f, hf⟩ := h3 K n q x hx i
    have hcoord : ∃ k : Fin n, x i k ≠ 0 := by
      by_contra! hz
      exact hx.1 i (funext hz)
    obtain ⟨k, hk⟩ := hcoord
    let r := m - (q - 1)
    have hr : q - 1 + r = m := Nat.add_sub_of_le hm
    have hg := f.property.mul (isHomogeneous_C_mul_X_pow ((x i k ^ r)⁻¹) k r)
    refine ⟨⟨f.1 * (C ((x i k ^ r)⁻¹) * X k ^ r), hr ▸ hg⟩, ?_⟩
    intro j
    change eval (x j) (f.1 * (C ((x i k ^ r)⁻¹) * X k ^ r)) = _
    rw [map_mul, hf j]
    by_cases hji : j = i
    · subst j
      simp [hk]
    · simp [hji]
  choose g hg using hsep
  intro y
  refine ⟨∑ i, y i • g i, ?_⟩
  funext j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hg]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_454332.main := by
  classical
  intro h1 h2 h3
  have eventual (K : Type 0) [Field K] [CharZero K] (n q p : ℕ)
      (P : Fin q → MvPolynomial (Fin n) K) (hp : 1 ≤ p)
      (hP : ∀ i, (P i).IsHomogeneous p) (hNC : PairwiseNonCollinear K P) :
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → LinearIndependent K (fun i : Fin q => (P i) ^ m) := by
    by_cases hall : ∀ i, ∃ (d : Fin n →₀ ℕ) (a : K), P i = monomial d a
    · choose d a heq using hall
      have ha (i : Fin q) : a i ≠ 0 := by
        intro hz
        exact hNC.1 i (by simp [heq i, hz])
      have hd : Function.Injective d := by
        intro i j hij
        by_contra hne
        apply hNC.2 i j hne (a i / a j)
        rw [heq i, heq j, hij, smul_monomial, smul_eq_mul, div_mul_cancel₀ _ (ha j)]
      exact ⟨1, h1 K n q p P d a hP hd ha heq⟩
    · push_neg at hall
      exact h2 K n q p P hp hP hNC hall
  refine ⟨?_, eventual, ?_⟩
  · intro K _ n q m x hx hm
    exact interpolate_from_separators h3 x hx hm
  · intro K _ _ n q p P hP hp hNC
    obtain ⟨M, hM⟩ := eventual K n q p P hp hP hNC
    exact ⟨M, fun m hm => surjective_of_independent P hP m (hM m hm)⟩

end OMA.R_mo_454332_R1
