import OMAStatements.S_mo_201925
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
Proof of Petrunin's smoothing operator properties on `S¹` (`2π`-periodic functions on `ℝ`):
1. Periodicity of `g(x) = ∫_0^x (f(t) - avg f) dt` follows from periodicity of `f - avg f` and
   `∫_0^{2π} (f(t) - avg f) dt = 0`.
2. By the Fundamental Theorem of Calculus, `deriv g x = f x - avg f`, giving `ContDiff ℝ (k + 1) g`
   (and `ContDiff ℝ ⊤ g` when `f` is `C^∞`).
3. If `petruninSmooth σ ε f` is `C^{k+2}` and `ε ≠ 0`, then
   `f x = avg f + ε⁻¹ * (deriv (petruninSmooth σ ε f) x - deriv σ x)` is `C^{k+1}`.
4. Each `iteratedDeriv j g` (`j ≤ k`) is continuous and `2π`-periodic, hence uniformly bounded on
   `ℝ`; choosing `ε₀ = (δ / 2) / (M + 1)` gives `C^k`-closeness within `δ`.
-/

namespace OMA.P_mo_201925

open OMA.S_mo_201925 MeasureTheory

private noncomputable def prim (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (f t - avg f)

private lemma hasDerivAt_prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x - avg f) x := by
  have hcont : Continuous (fun t => f t - avg f) := hf.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (nhds x))
    hcont.continuousAt

private lemma deriv_prim {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (prim f) = fun x => f x - avg f := by
  ext x
  exact (hasDerivAt_prim hf x).deriv

private lemma periodic_prim {f : ℝ → ℝ} (hf : Continuous f)
    (hfper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (prim f) (2 * Real.pi) := by
  intro x
  unfold prim
  have hcont : Continuous (fun t => f t - avg f) := hf.sub continuous_const
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 x)
    (hcont.intervalIntegrable (μ := volume) x (x + 2 * Real.pi))
  rw [← hadd]
  have hper_sub : Function.Periodic (fun t => f t - avg f) (2 * Real.pi) := fun t => by
    simp [hfper t]
  have hshift : ∫ t in x..(x + 2 * Real.pi), (f t - avg f) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (f t - avg f) := by
    have h := hper_sub.intervalIntegral_add_eq x 0
    simpa using h
  have hzero : ∫ t in (0 : ℝ)..(2 * Real.pi), (f t - avg f) = 0 := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, avg]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  rw [hshift, hzero, add_zero]

private lemma contDiff_prim_nat {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m : ℕ∞) f) :
    ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (prim f) := by
  have hfc : Continuous f := hf.continuous
  have hcast : (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) + 1 := by
    norm_cast
  rw [hcast, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_prim hfc x).differentiableAt, fun h => by simp at h, ?_⟩
  rw [deriv_prim hfc]
  exact hf.sub contDiff_const

private lemma contDiff_prim_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (prim f) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_prim_nat (hf.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (n : ℕ∞) f)).of_le
    (by exact_mod_cast Nat.le_succ n)

private lemma periodic_deriv {h : ℝ → ℝ} {T : ℝ} (hh : Function.Periodic h T) :
    Function.Periodic (deriv h) T := by
  intro x
  have heq : (fun t => h (t + T)) = h := funext hh
  have hcomp : deriv (fun t => h (t + T)) x = deriv h (x + T) := deriv_comp_add_const h T x
  rw [← hcomp, heq]

private lemma periodic_iteratedDeriv {h : ℝ → ℝ} {T : ℝ} (hh : Function.Periodic h T) :
    ∀ j : ℕ, Function.Periodic (iteratedDeriv j h) T
  | 0 => by simpa [iteratedDeriv_zero] using hh
  | j + 1 => by
    intro x
    rw [iteratedDeriv_succ]
    exact periodic_deriv (periodic_iteratedDeriv hh j) x

private lemma exists_bound_of_periodic_continuous {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |h x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hT : 0 < 2 * Real.pi := by positivity
  let n : ℤ := ⌊x / (2 * Real.pi)⌋
  let y : ℝ := x - n * (2 * Real.pi)
  have hy0 : 0 ≤ y := by
    have hle : (n : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have hmul : (n : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ hT).mp hle
    linarith [show y = x - (n : ℝ) * (2 * Real.pi) from rfl]
  have hy1 : y ≤ 2 * Real.pi := by
    have hlt : x / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x < ((n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hT).mp hlt
    linarith [show y = x - (n : ℝ) * (2 * Real.pi) from rfl]
  have hxy : h x = h y := by
    have hx : x = y + (n : ℤ) * (2 * Real.pi) := by
      dsimp [y]
      ring
    rw [hx]
    exact hper.int_mul n y
  rw [hxy]
  exact (Real.norm_eq_abs (h y) ▸ hC y ⟨hy0, hy1⟩).trans (le_max_left _ _)

end OMA.P_mo_201925

open OMA.S_mo_201925 OMA.P_mo_201925

theorem OMA.solution : type_of% @OMA.S_mo_201925.main := by
  intro k f σ hfper hfk hσper hσtop
  have hfc : Continuous f := hfk.continuous
  have hσc : Continuous σ := hσtop.continuous
  have hprim_per : Function.Periodic (prim f) (2 * Real.pi) := periodic_prim hfc hfper
  have hprim_k1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (prim f) := contDiff_prim_nat hfk
  have hsmooth_eq : ∀ ε : ℝ, petruninSmooth σ ε f = fun x => σ x + ε * prim f x := fun _ => rfl
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      simp only [petruninSmooth, hσper x]
      congr 2
      exact hprim_per x
    · rw [hsmooth_eq ε]
      exact (hσtop.of_le (WithTop.coe_le_coe.mpr le_top)).add (contDiff_const.mul hprim_k1)
    · intro hS
      have hderivS : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (deriv (petruninSmooth σ ε f)) := by
        have h := hS
        have hcast : (((k + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) = (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 := by
          norm_cast
        rw [hcast, contDiff_succ_iff_deriv] at h
        exact h.2.2
      have hderiv_eq : deriv (petruninSmooth σ ε f) = fun x => deriv σ x + ε * (f x - avg f) := by
        ext x
        have h1 : HasDerivAt σ (deriv σ x) x :=
          (hσtop.differentiable (by decide) x).hasDerivAt
        have h2 : HasDerivAt (fun t => ε * prim f t) (ε * (f x - avg f)) x :=
          (hasDerivAt_prim hfc x).const_mul ε
        exact (h1.add h2).deriv
      have hf_eq : f = fun x => avg f + ε⁻¹ * (deriv (petruninSmooth σ ε f) x - deriv σ x) := by
        ext x
        rw [hderiv_eq]
        field_simp [hε]
        ring
      have hderivσ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (deriv σ) :=
        ((contDiff_infty_iff_deriv.mp hσtop).2).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [hf_eq]
      exact contDiff_const.add (contDiff_const.mul (hderivS.sub hderivσ))
    · intro hftop
      rw [hsmooth_eq ε]
      exact hσtop.add (contDiff_const.mul (contDiff_prim_top hftop))
  · intro δ hδ hclose
    have hbound : ∀ j : ℕ, j ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv j (prim f) x| ≤ C := by
      intro j hj
      have hj_le : (j : WithTop ℕ∞) ≤ (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ_of_le hj
      have hcontj : Continuous (iteratedDeriv j (prim f)) :=
        hprim_k1.continuous_iteratedDeriv j hj_le
      exact exists_bound_of_periodic_continuous hcontj (periodic_iteratedDeriv hprim_per j)
    choose C hC0 hCb using fun j : Fin (k + 1) => hbound j.1 (Nat.lt_succ_iff.mp j.2)
    let M : ℝ := ∑ j : Fin (k + 1), C j
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hC0 j
    refine ⟨(δ / 2) / (M + 1), by positivity, fun ε hε0 hεlt j hj x => ?_⟩
    have hσat : ContDiffAt ℝ (j : ℕ∞) σ x := (hσtop.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hgat : ContDiffAt ℝ (j : ℕ∞) (prim f) x :=
      (hprim_k1.of_le (by exact_mod_cast Nat.le_succ_of_le hj)).contDiffAt
    have hiter : iteratedDeriv j (petruninSmooth σ ε f) x =
        iteratedDeriv j σ x + ε * iteratedDeriv j (prim f) x := by
      have heq : petruninSmooth σ ε f = σ + (fun t => ε * prim f t) := rfl
      rw [heq, iteratedDeriv_add hσat (contDiffAt_const.mul hgat),
        iteratedDeriv_const_mul ε hgat]
    have hCjf : |iteratedDeriv j (prim f) x| ≤ M := by
      let jf : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      calc |iteratedDeriv j (prim f) x| ≤ C jf := hCb jf x
        _ ≤ ∑ i : Fin (k + 1), C i :=
          Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ jf)
    have h1 : |iteratedDeriv j σ x - iteratedDeriv j f x| < δ / 2 := hclose j hj x
    have h2 : |ε * iteratedDeriv j (prim f) x| < δ / 2 := by
      rw [abs_mul]
      calc |ε| * |iteratedDeriv j (prim f) x|
          ≤ |ε| * M := mul_le_mul_of_nonneg_left hCjf (abs_nonneg ε)
        _ ≤ |ε| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
        _ < ((δ / 2) / (M + 1)) * (M + 1) :=
          mul_lt_mul_of_pos_right hεlt (by linarith)
        _ = δ / 2 := div_mul_cancel₀ _ (by linarith)
    rw [hiter]
    have htri : |iteratedDeriv j σ x + ε * iteratedDeriv j (prim f) x - iteratedDeriv j f x| ≤
        |iteratedDeriv j σ x - iteratedDeriv j f x| + |ε * iteratedDeriv j (prim f) x| := by
      have : iteratedDeriv j σ x + ε * iteratedDeriv j (prim f) x - iteratedDeriv j f x =
          (iteratedDeriv j σ x - iteratedDeriv j f x) + ε * iteratedDeriv j (prim f) x := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
