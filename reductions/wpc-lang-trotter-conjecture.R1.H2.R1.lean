import OMAReductions.R_wpc_lang_trotter_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Separate the classical torsion and Frobenius ingredients of the fixed nonzero trace
problem from the positive-constant asymptotic. If the density limit vanishes, a
finite-level obstruction and Frobenius compatibility give finiteness. A finite
set contributes zero after the normalization in the original statement.
-/

open Filter IsDedekindDomain NumberField OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1

/-- Finite sets contribute zero to the normalized counting function. -/
private lemma finite_normalized_count {α : Type*} {S : Set α}
    (hS : S.Finite) (size : α → ℝ) :
    Tendsto (fun x : ℝ => ({a ∈ S | size a ≤ x}.ncard : ℝ) * Real.log x / Real.sqrt x)
      atTop (𝓝 0) := by
  have ratio : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have upper : Tendsto (fun x : ℝ => (S.ncard : ℝ) * (Real.log x / Real.sqrt x))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ratio
  refine squeeze_zero' ?_ ?_ upper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx))
      (Real.sqrt_nonneg x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg x))
    have hSubset : {a ∈ S | size a ≤ x} ⊆ S := fun _ h => h.1
    exact_mod_cast Set.ncard_le_ncard hSubset hS

/-- Only finitely many height-one primes contain a given nonzero modulus. -/
private lemma finite_places_dividing (m : ℕ) (hm : m ≠ 0) :
    {v : FinitePlace | (m : 𝓞 ℚ) ∈ v.asIdeal}.Finite := by
  let I := Ideal.span ({(m : 𝓞 ℚ)} : Set (𝓞 ℚ))
  have hI : I ≠ 0 := by
    change Ideal.span ({(m : 𝓞 ℚ)} : Set (𝓞 ℚ)) ≠ ⊥
    exact Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hm)
  simpa only [I, Ideal.dvd_span_singleton] using Ideal.finite_factors hI

/-- The torsion over an algebraic closure of a characteristic-zero field has rank two. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∀ n : ℕ, Nonempty (torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))

/-- The algebraic density limit exists, and its zeros are finite-level obstructions.
The classical proof uses Serre's open image theorem and positive local Euler factors.
See Jones, Averages of elliptic curve constants, §2.1. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    ∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
    ∃ C : ℝ,
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r) atTop (𝓝 C) ∧
      (C = 0 → ∃ n : ℕ, ∀ M ∈ galoisImage (coordinates n),
        M.trace ≠ (r : ZMod n.factorial))

/-- At a good place prime to the modulus, a Frobenius element on torsion realizes the trace.
See Jones and Vissuet, Elliptic curves with missing Frobenius traces, §1. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℤ) (m : ℕ), m ≠ 0 →
    ∀ (coordinates : torsion E m ≃+ (Fin 2 → ZMod m)) (v : FinitePlace),
      v ∈ goodPlacesWithTrace E r → (m : 𝓞 ℚ) ∉ v.asIdeal →
      ∃ M ∈ galoisImage coordinates, M.trace = (r : ZMod m)

/-- The positive-constant part of the fixed nonzero trace asymptotic. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    ∀ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ), 0 < C →
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r) atTop (𝓝 C) →
      Tendsto (fun x : ℝ =>
        ({v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ x}.ncard : ℝ) *
          Real.log x / Real.sqrt x) atTop (𝓝 C)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_lang_trotter_conjecture_R1.H2 := by
  classical
  intro hTorsion hLimit hFrobenius hPositive E hE hCM r hr hBounds
  let coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial) :=
    fun n => Classical.choice (hTorsion E n)
  obtain ⟨C, hC, obstruction⟩ := hLimit E hCM r hr coordinates
  have hC_nonneg : 0 ≤ C := by
    refine ge_of_tendsto' hC fun n => ?_
    exact mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) ((hBounds coordinates).2.2 n).2.1
  have finite_if_zero : C = 0 → (goodPlacesWithTrace E r).Finite := by
    intro hzero
    obtain ⟨n, hn⟩ := obstruction hzero
    have hm : n.factorial ≠ 0 := Nat.factorial_ne_zero n
    refine (finite_places_dividing n.factorial hm).subset ?_
    intro v hv
    by_contra hcoprime
    obtain ⟨M, hM, ht⟩ := hFrobenius E r n.factorial hm (coordinates n) v hv hcoprime
    exact hn M hM ht
  refine ⟨coordinates, C, hC, ?_, finite_if_zero⟩
  rcases hC_nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact finite_normalized_count (finite_if_zero hzero.symm) (fun v => (residueSize v : ℝ))
  · exact hPositive E hCM r hr coordinates C hpos hC

end OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1
