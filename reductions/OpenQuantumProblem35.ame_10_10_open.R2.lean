import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib

-- Reduction OpenQuantumProblem35.ame_10_10_open.R2 of Open Quantum Problem 35: AME(10, 10)
-- Credit: @MBimrose

/-!
# Reduction of `AME(10, 10)` to a length-ten code of minimum distance six over ten symbols

A minimal-support `AME(10,10)` state can be constructed from an orthogonal array
`OA(10^5, 10, 10, 5)` of index one
(Goyeneche--Alsina--Latorre--Riera--Życzkowski, Phys. Rev. A 92, 032316 (2015)), i.e. a set `C` of
`10^5` words in `[10]^10` such that any two distinct words differ in at least six coordinates:
a (possibly non-linear) code of length `10`, size `10^5` and minimum distance `6` over an alphabet
of ten symbols -- equivalently a `[10,5,6]_{10}` MDS code.  The associated state is the uniform
superposition over `C`, with amplitude `1/sqrt(10^5)` on the words of `C`.  This construction is
one-way: it produces a minimal-support `AME(10,10)` state from such a code, but not every
`AME(10,10)` state arises this way.

* `H1` (the open combinatorial core): such a code exists.  This is a finite combinatorial object
  in `[10]^10`, not a statement about amplitudes in `ℂ^(10^10)`; it is a sufficient classical
  minimal-support formulation of `AME(10,10)` via the `5`-uniform orthogonal array, and it is what
  a search or a design construction has to produce.
* `H2` (the analytic half): for every such code the uniform superposition over it has maximally
  mixed five-party marginals in every party order.  The proof is a counting argument, not a
  numerical check of the `252` marginals: for any five parties the projection `C → [10]^5` is
  injective (distance `≥ 6`) and therefore bijective (`10^5 = |[10]^5|`), so every five-party
  marginal is maximally mixed.  `H2` is proved sorry-free in the companion step file
  `OpenQuantumProblem35.ame_10_10_open.R2.H2.lean`.
* `main` proves the remaining packaging: the state is normalized (a sum over the `10^5` words),
  and `H2` for every permutation of the parties gives `IsAME`.

Credit: @MBimrose
-/

namespace OMA.R_OpenQuantumProblem35_ame_10_10_open_R2

open OpenQuantumProblem35
open scoped BigOperators

/-- `H1` (the open combinatorial core): there is a set of `10^5` words in `[10]^10` any two of
which differ in at least six coordinates, i.e. an orthogonal array `OA(10^5, 10, 10, 5)` of index
one, equivalently a `[10,5,6]_{10}` MDS code. -/
def H1 : Prop :=
  ∃ C : Finset (Config 10 10),
    C.card = 10 ^ 5 ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card

/-- `H2` (the analytic half): for every set of `10^5` words of `[10]^10` whose members differ
pairwise in at least six coordinates, the uniform superposition over it has maximally mixed
five-party marginals in every party order. -/
def H2 : Prop :=
  ∀ (C : Finset (Config 10 10)), C.card = 10 ^ 5 →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card) →
    ∀ π : Equiv.Perm (Fin 10),
      HasMaximallyMixedFirstReduction (n := 10) (d := 10) (10 / 2) (Nat.div_le_self 10 2)
        (permuteState π (mkStateVector fun x : Config 10 10 => if x ∈ C then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0))

/-- The squared modulus of the amplitude `1/sqrt(10^5)` is `1/10^5`. -/
lemma norm_sqrt_amp_sq : ‖((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ)‖ ^ 2 = ((10 ^ 5 : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) ≤ Real.sqrt (10 ^ 5 : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (10 ^ 5 : ℝ) ^ 2 = (10 ^ 5 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : ‖((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ)‖ = (Real.sqrt (10 ^ 5 : ℝ))⁻¹ := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, inv_pow, hsq]

/-- The amplitude times its conjugate is `1/10^5`. -/
lemma sqrt_amp_mul_star :
    ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) =
      ((10 ^ 5 : ℂ))⁻¹ := by
  have hsq : Real.sqrt (10 ^ 5 : ℝ) * Real.sqrt (10 ^ 5 : ℝ) = (10 ^ 5 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hprod : (Real.sqrt (10 ^ 5 : ℝ))⁻¹ * (Real.sqrt (10 ^ 5 : ℝ))⁻¹ =
      ((10 ^ 5 : ℝ))⁻¹ := by
    rw [← mul_inv, hsq]
  have h1 : ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) =
      (((Real.sqrt (10 ^ 5 : ℝ))⁻¹ * (Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp
  rw [h1, hprod, Complex.ofReal_inv]
  norm_num

/-- The uniform superposition over a set `C` of `10^5` words of `[10]^10`, with amplitude
`1/sqrt(10^5)`, is normalized. -/
lemma norm_codeState (C : Finset (Config 10 10)) (hcard : C.card = 10 ^ 5) :
    IsNormalized (mkStateVector fun x : Config 10 10 => if x ∈ C then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0) := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq]
  have hcongr : ∀ x : Config 10 10,
      ‖(mkStateVector fun y : Config 10 10 => if y ∈ C then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0) x‖ ^ 2 =
        (if x ∈ C then ((10 ^ 5 : ℝ))⁻¹ else 0) := by
    intro x
    by_cases hx : x ∈ C
    · simp only [hx, if_pos, norm_sqrt_amp_sq]
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ => hcongr x]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  rw [hcard]
  norm_num

/-- `H1` and `H2` give `ExistsAME 10 10`: the uniform superposition over the code is normalized
and every permutation of the parties has a maximally mixed five-party marginal. -/
theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_10_10_open := by
  intro h1 h2
  obtain ⟨C, hcard, hdist⟩ := h1
  exact ⟨mkStateVector fun x : Config 10 10 => if x ∈ C then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0,
    norm_codeState C hcard, fun π => h2 C hcard hdist π⟩

end OMA.R_OpenQuantumProblem35_ame_10_10_open_R2
