import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1
import Mathlib




/-! Crofton area estimate for disjoint nonsplit angular rectangles. -/
-- ===== EHP.Definitions =====


/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

section

noncomputable section

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/-- Exact algebraic description of the equality family. -/
def IsExtremalForm (n : ℕ) (p : ℂ[X]) : Prop :=
  ∃ z₀ v : ℂ, ‖v‖ = 1 ∧ p = extremalPolynomial n z₀ v

/-- Finite length must be proved separately; it is not an implicit convention. -/
def LengthFiniteness : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree → length p < ⊤

/-- This definition records the open main inequality; it is not a proof. -/
def MainInequality : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    length p ≤ length (model n)

/-- This definition records the open equality classification. -/
def EqualityClassification : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    (length p = length (model n) ↔ IsExtremalForm n p)

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

/-- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
theorem isExtremalForm_iff_exp (n : ℕ) (p : ℂ[X]) :
    IsExtremalForm n p ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I)) := by
  constructor
  · rintro ⟨z₀, v, hv, hp⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
    exact ⟨z₀, θ, by simpa [extremalPolynomial, hθ] using hp⟩
  · rintro ⟨z₀, θ, hp⟩
    exact ⟨z₀, Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hp⟩

end EHP
end
end

-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0 < n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h

end EHP
end
end

-- ===== EHP.CriticalValues =====


section

noncomputable section

open Polynomial

namespace EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}

/-- Multiplicities are not discarded in the proof: the derivative roots,
together with one copy of every distinct root, recover the entire root multiset. -/
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']

/-- If every critical point of a nonconstant monic polynomial is a zero,
then that polynomial is a power of a monic linear polynomial. -/
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]

/-- Algebraic classification of polynomials with one finite critical value.
For degree one the hypothesis is vacuous, and the conclusion still holds. -/
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)

end EHP
end
end

-- ===== EHP.RegularFibers =====


section

noncomputable section

open Polynomial

namespace EHP

theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)

theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn

theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz

theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)

/-- A regular value has exactly n distinct preimages. -/
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]

end EHP
end
end

-- ===== EHP.Symmetries =====


section

noncomputable section

open Polynomial
open scoped MeasureTheory

namespace EHP

theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]

/-- Rotations and translations of the source preserve geometric length. -/
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a

theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]

/-- A rotation of the target does not change the lemniscate as a set. -/
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]

/-- Every monic linear polynomial has the model length. -/
theorem length_eq_model_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p = length (model 1) := by
  have hpoly : (model 1).comp (X + C (p.coeff 0 + 1)) = p := by
    rw [hp.eq_X_add_C hn]
    simp [model]
    ring
  rw [← hpoly]
  exact length_comp_translate (model 1) (p.coeff 0 + 1)

/-- The equality classification has no exceptional linear case. -/
theorem isExtremalForm_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : IsExtremalForm 1 p := by
  refine ⟨-(p.coeff 0 + 1), 1, by simp, ?_⟩
  rw [hp.eq_X_add_C hn]
  simp [extremalPolynomial]
  ring

/-- Each member of the proposed equality family has exactly the model length.
This is the sufficiency direction, and uses no maximality assertion. -/
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv

theorem length_eq_model_of_isExtremalForm {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : IsExtremalForm n p) : length p = length (model n) := by
  rcases hp with ⟨z₀, v, hv, rfl⟩
  exact length_extremalPolynomial n hn z₀ v hv

theorem degree_one_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 1) :
    length p ≤ length (model 1) ∧
      (length p = length (model 1) ↔ IsExtremalForm 1 p) := by
  have h := length_eq_model_of_natDegree_one p hp hn
  exact ⟨h.le, ⟨fun _ => isExtremalForm_of_natDegree_one p hp hn, fun _ => h⟩⟩

end EHP
end
end

-- ===== EHP.BasicGeometry =====


section

noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

def sublevel (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ < 1}

theorem frontier_sublevel_eq_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    frontier (sublevel p) = lemniscate p := by
  have he : sublevel p = p.eval ⁻¹' Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [sublevel]
  have hopen := (p.isOpenQuotientMap_eval hn.ne').isOpenMap
  rw [he, ← hopen.preimage_frontier_eq_frontier_preimage p.continuous
    (Metric.ball 0 1), frontier_ball (0 : ℂ) one_ne_zero]
  ext z
  simp [lemniscate]

theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]

theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous

theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)

/-- A direct Hausdorff measure upper bound on the unit circle. This proof
uses the Lipschitz circle parameterization, and does not assume an arclength identity. -/
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h

theorem length_X_lt_top : length (X : ℂ[X]) < ⊤ := by
  have hset : lemniscate (X : ℂ[X]) = Metric.sphere 0 1 := by
    ext z
    simp [lemniscate]
  unfold length
  rw [hset]
  exact lt_of_le_of_lt hausdorffMeasure_unitCircle_le ENNReal.ofReal_lt_top

theorem length_model_one_lt_top : length (model 1) < ⊤ := by
  have h : length (model 1) = length (X : ℂ[X]) := by
    simpa [model, sub_eq_add_neg] using length_comp_translate (X : ℂ[X]) (-1)
  rw [h]
  exact length_X_lt_top

theorem length_lt_top_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p < ⊤ := by
  rw [length_eq_model_of_natDegree_one p hp hn]
  exact length_model_one_lt_top

end EHP
end
end

-- ===== EHP.RegularLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)

/-- The Hausdorff length is finite when the unit circle contains no critical
value. The singular critical-level case is a separate proof obligation. -/
theorem length_lt_top_of_regular_level (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hregular : ∀ z ∈ lemniscate p, p.derivative.eval z ≠ 0) :
    length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro z hz
  have h := finiteAtFilter_preimage_of_nonzero_derivative p.eval z (p.derivative.eval z)
    (p.hasStrictDerivAt z) (hregular z hz) (Metric.sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
  rwa [← lemniscate_eq_preimage_sphere] at h

end EHP
end
end

-- ===== EHP.RegularCovering =====


section

noncomputable section

open Polynomial Topology Filter
open scoped Topology

namespace EHP

/-- A polynomial is a local homeomorphism above every regular value. -/
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- The full inverse image, with every sheet included, is a finite covering
away from the critical values. -/
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p

/-- The derivative of any inverse chart is the reciprocal of the
polynomial derivative at its preimage. -/
theorem inverse_chart_hasStrictDerivAt (p : ℂ[X]) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = p.eval) (w : ℂ) (hw : w ∈ e.target)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w := by
  have hd : p.derivative.eval (e.symm w) ≠ 0 := by
    intro hzero
    apply hregular
    refine ⟨e.symm w, hzero, ?_⟩
    calc
      p.eval (e.symm w) = e (e.symm w) := congrFun he.symm _
      _ = w := e.right_inv hw
  apply e.hasStrictDerivAt_symm hw hd
  simpa only [he] using p.hasStrictDerivAt (e.symm w)

end EHP
end
end

-- ===== EHP.LocalPower =====


section

noncomputable section

open Polynomial

namespace EHP

/-- A polynomial has the local normal form of a power map at every point.
The coordinate has nonzero derivative, even at a multiple critical point.
The power identity is global; the chosen coordinate is differentiable locally. -/
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1 <;> first | rfl | simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he

end EHP
end
end

-- ===== EHP.PowerCurves =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Local differentiability gives a finite-length image of a compact,
finite-length set. No arc-integral identity is used here. -/
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite

theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num

/-- The two radial directions solving the unit-circle equation after taking
the modulus. Only the values on the real interval [0,1] are used. -/
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)

def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)

theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]

theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'

theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩

theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr

/-- Every point of the power-model curve in the unit disk belongs to one
of the radial arms, up to multiplication by an m-th root of unity. -/
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm

theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS

theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩

theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
    have hXC : (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 := by simp
    rw [hXC, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h

theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm

theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm

end EHP
end
end

-- ===== EHP.LengthFiniteness =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Every nonconstant polynomial lemniscate has finite geometric length,
including levels through multiple critical points. -/
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h

/-- The exact general finiteness target, separate from the extremal inequality. -/
theorem lengthFiniteness : LengthFiniteness := by
  intro p hn
  exact length_lt_top p hn

end EHP
end
end

-- ===== EHP.HausdorffDistortion =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- A complex derivative controls the distortion of Hausdorff length on
every sufficiently small subset, rather than just on a chosen curve. -/
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)

/-- The reverse bound follows from the local inverse. The constants may be
chosen arbitrarily close to the reciprocal derivative norm. -/
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h

end EHP
end
end

-- ===== EHP.ImageLengthMeasure =====


section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- Pull geometric image length back to the original compact set. -/
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))

theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩

theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)

theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)

end EHP
end
end

-- ===== EHP.ConformalLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)

/-- Any limit of local image/source length ratios equals the modulus of
the conformal derivative. This is a pointwise statement on the support
of the source length measure. -/
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)

/-- The image length, pulled back to the source, has density equal to
the modulus of the conformal derivative. -/
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm

/-- The exact change in geometric length under an injective conformal map
on a compact finite-length set. It includes singular source curves. -/
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm

/-- The same identity on arbitrary Borel pieces of the compact source set.
This permits disjoint partitions of a target curve into inverse charts. -/
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass

theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : Set.InjOn f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf

end EHP
end
end

-- ===== EHP.InverseLength =====


section

noncomputable section

open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- The sum over distinct preimages in the inverse-image length formula.
At a critical preimage the reciprocal modulus is interpreted in ENNReal. -/
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹

section Branches

variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)

def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)

theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw

theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq

theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv

theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩

theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw

theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm

theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm

end Branches

/-- Borel pieces of a compact set remain Borel under an injective
continuous parameterization. -/
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)

/-- A local inverse-image formula on Borel pieces, so that different
covering neighborhoods may subsequently be joined without overlap. -/
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)

/-- In a single covering neighborhood all sheets contribute to the
geometric inverse-image length. -/
theorem inverse_length_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) :
    μH[1] (p.eval ⁻¹' S) = ∫⁻ w in S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' S) =
      ∫⁻ w in S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw))]
    apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e S hbase,
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e S hbase)
      (fun i => (hS.image_of_continuousOn (hcont i)).measurableSet)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) S :=
      p.derivative.continuous.comp_continuousOn (hcont i)
    exact hc.enorm.inv.aemeasurable hS.measurableSet

end EHP
end
end

-- ===== EHP.InverseLengthGlobal =====


section

noncomputable section

open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Length of the inverse image, viewed as a measure on the target. -/
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))

theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]

/-- Local equality of restrictions determines a measure on a Lindelof set. -/
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)

theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w

theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv

theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable

/-- Equality of the inverse-image length measure and the inverse-speed
density on the whole set of regular values. -/
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA

/-- The inverse-image arclength formula holds at critical levels as well.
The finitely many critical values and all their finite fibers have zero
one-dimensional Hausdorff measure. -/
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV

theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h

theorem inverse_length_compact_inter (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤)
    (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ K)) =
      ∫⁻ w in A ∩ K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ A)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K A hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA] using h

/-- The manuscript's inverse-branch integral for the lemniscate itself,
including all critical-level cases. -/
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)

end EHP
end
end

-- ===== EHP.RealMultiplicity =====


section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

/-- A nonzero strict derivative gives an actual injective neighborhood. -/
theorem exists_injective_open_of_strictDeriv (f : ℝ → ℝ) (x d : ℝ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hf.eventually_left_inverse hd)
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb heq
  calc
    a = hf.localInverse f d x hd (f a) := (hsub ha).symm
    _ = hf.localInverse f d x hd (f b) := congrArg _ heq
    _ = b := hsub hb

/-- Local injectivity on a measurable real set can be organized into a
countable disjoint measurable partition. -/
theorem exists_injective_measurable_partition (f : ℝ → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℝ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℝ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))

/-- Geometric fiber cardinality, with infinity allowed and no multiplicities
assigned to tangencies. -/
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)

/-- On a disjoint injective partition, each fiber is counted by the
indicators of the images of the pieces. -/
theorem realFiberCount_eq_tsum (f : ℝ → ℝ) (S : Set ℝ) (T : ℕ → Set ℝ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℝ) :
    realFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℝ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact hinj i (hmem k) hi ((hvalue k).trans x.2.2.symm)
  calc
    realFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]

/-- The one-dimensional area formula on a measurable set of regular
points. Its left side counts distinct inverse images. -/
theorem real_area_formula_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |d x| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasDerivAt.hasDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℝ, realFiberCount f S y) =
        ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact realFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |d x| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |d x| := by
      rw [← hcover, lintegral_iUnion hTm hdis]

theorem realFiberCount_measurable_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    Measurable (realFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
    exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
  have heq : realFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (realFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))

/-- The real one-dimensional Sard statement needed for tangent slices. -/
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]

/-- The real area formula also includes critical points. Their images
have measure zero; no assumption of finite or simple critical points is used. -/
theorem real_area_formula (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 := by
    apply image_derivative_zero_null f C
    intro x hx
    simpa only [hx.2] using (hf x hx.1).hasDerivAt
  have hcount : (fun y => realFiberCount f S y) =ᵐ[volume]
      (fun y => realFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨⟨hx, ?_⟩, heq⟩
      intro hxC
      exact hy ⟨x, hxC, heq⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx.1, heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |d x|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, real_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
  have hsplit : G ∪ C = S := by
    exact Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]

theorem realFiberCount_aemeasurable (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    AEMeasurable (realFiberCount f S) volume := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 := image_derivative_zero_null f C
    (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
  have hm := realFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx.1, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩

end EHP
end
end

-- ===== EHP.CircleLength =====


section

noncomputable section

open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Geometric Hausdorff length of a circular arc, with no repeated endpoint. -/
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hmeasureS : μH[1] S = ENNReal.ofReal (b - a) := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ENNReal.ofReal_lt_top) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h

/-- This checks the geometric normalization of the length measure exactly. -/
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]

end EHP
end
end

-- ===== EHP.WeightedConformalLength =====


section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace EHP

/-- Pushing the pulled-back image length forward recovers exactly the
geometric length measure on the image. -/
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩

/-- Weighted arclength substitution for an injective conformal map on a
compact set. No regularity of the set itself is imposed. -/
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)

end EHP
end
end

-- ===== EHP.CircleIntegral =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Lebesgue measure of a real parameter interval is its geometric length
after the canonical embedding into the complex plane. -/
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩

/-- Arclength substitution on a circular arc shorter than one full turn. -/
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h

/-- The common endpoints of the two semicircles are negligible for length. -/
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Integration against geometric arclength on the entire unit circle.
The double occurrence of the endpoints in the real interval has measure zero. -/
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]

/-- Angular integral representation, with distinct inverse points in each fiber. -/
theorem length_eq_inverseSpeed_angle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ t in Set.Icc (-Real.pi) Real.pi,
      inverseSpeed p (Complex.exp (t * Complex.I)) := by
  rw [length_eq_inverseSpeed_circle p hn]
  exact lintegral_unitCircle _ (inverseSpeed_measurable p hn)

end EHP
end
end

-- ===== EHP.ProjectionAverage =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem integral_abs_sin_pi : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
  have heq : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [heq, integral_sin]
  norm_num

theorem integral_abs_sin_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.sin (a - θ)|) = 2 := by
  have hper : Function.Periodic (fun θ : ℝ => |Real.sin θ|) Real.pi := by
    intro θ
    simp [Real.sin_add_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => |Real.sin θ|) a]
  have h := hper.intervalIntegral_add_eq (a - Real.pi) 0
  simpa only [sub_add_cancel, sub_zero, zero_add, integral_abs_sin_pi] using h

/-- Averaging the absolute normal component of a vector over unoriented
line directions gives twice its Euclidean norm. -/
theorem integral_absolute_normal_projection (v : ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) = 2 * ‖v‖ := by
  have heq (θ : ℝ) : |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im| =
      ‖v‖ * |Real.sin (v.arg - θ)| := by
    have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
        (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
      calc
        Complex.exp (-(θ : ℂ) * Complex.I) * v =
            Complex.exp (-(θ : ℂ) * Complex.I) *
              ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
          congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
        _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
              Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
        _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
    rw [hc]
    simp [Complex.mul_im, Complex.exp_im, abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_sub]
  ring

/-- The same normalization in nonnegative-integral form, for use with
Tonelli's theorem. -/
theorem lintegral_absolute_normal_projection (v : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) =
        2 * (‖v‖₊ : ℝ≥0∞) := by
  have hc : Continuous (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) := by
    fun_prop
  have hi : IntegrableOn (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|)
      (Set.Icc (0 : ℝ) Real.pi) volume := hc.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => abs_nonneg _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_absolute_normal_projection, ENNReal.ofReal_mul (by norm_num)]
  simp [enorm_eq_nnnorm]

end EHP
end
end

-- ===== EHP.Normalization =====


section

noncomputable section

open Polynomial

namespace EHP

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring

/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree

def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))

/-- Centering is a translation, preserves the degree and monicity, and
preserves the geometric length exactly. -/
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring

end EHP
end
end

-- ===== EHP.ExteriorCoordinate =====


section

noncomputable section

open Polynomial Filter
open scoped Topology

namespace EHP

/-- The reciprocal coordinate at infinity. Near zero its denominator is
the root of the reversed monic polynomial that is close to one. -/
def reciprocalCoordinate (p : ℂ[X]) (t : ℂ) : ℂ :=
  t / (p.reverse.eval t) ^ ((p.natDegree : ℂ)⁻¹)

theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]

theorem reciprocalCoordinate_zero (p : ℂ[X]) : reciprocalCoordinate p 0 = 0 := by
  simp [reciprocalCoordinate]

theorem reciprocalCoordinate_hasStrictDerivAt (p : ℂ[X]) (hp : p.Monic) :
    HasStrictDerivAt (reciprocalCoordinate p) 1 0 := by
  have hroot := (p.reverse.hasStrictDerivAt 0).cpow_const
    (c := (p.natDegree : ℂ)⁻¹) (by simp [reverse_eval_zero p hp, Complex.slitPlane])
  simpa [reciprocalCoordinate, reverse_eval_zero p hp] using!
    (hasStrictDerivAt_id (0 : ℂ)).div hroot (by simp [reverse_eval_zero p hp])

theorem reciprocalCoordinate_analyticAt (p : ℂ[X]) (hp : p.Monic) :
    AnalyticAt ℂ (reciprocalCoordinate p) 0 := by
  have hpoly : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 (Set.mem_univ _)
  exact analyticAt_id.div
    (hpoly.cpow analyticAt_const (by simp [reverse_eval_zero p hp, Complex.slitPlane]))
    (by simp [reverse_eval_zero p hp])

theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹

/-- The local coordinate converts the polynomial at infinity into a power.
This is an exact identity, not just a leading-term asymptotic. -/
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0 < p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    Complex.cpow_nat_inv_pow _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]

/-- A normalized analytic inverse in the reciprocal variable. It is
constructed by the inverse function theorem, without assuming an exterior
uniformization or a polynomial inverse branch. -/
theorem exists_inverse_reciprocalCoordinate (p : ℂ[X]) (hp : p.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasStrictDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCoordinate p (g t) = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g (reciprocalCoordinate p t) = t) := by
  have ha := reciprocalCoordinate_analyticAt p hp
  have hd := reciprocalCoordinate_hasStrictDerivAt p hp
  have hdval : deriv (reciprocalCoordinate p) 0 = 1 := hd.hasDerivAt.deriv
  have hdn : deriv (reciprocalCoordinate p) 0 ≠ 0 := by rw [hdval]; exact one_ne_zero
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hdn
  have hg0 : g (reciprocalCoordinate p 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hga : AnalyticAt ℂ g 0 := by
    simpa [reciprocalCoordinate_zero] using ha.analyticAt_localInverse hdn
  have hgd : HasStrictDerivAt g 1 0 := by
    simpa [hdval, reciprocalCoordinate_zero] using ha.hasStrictDerivAt.to_localInverse hdn
  refine ⟨g, hga, ?_, hgd, ?_, ?_⟩
  · simpa [reciprocalCoordinate_zero] using hg0
  · simpa [reciprocalCoordinate_zero] using ha.hasStrictDerivAt.eventually_right_inverse hdn
  · exact ha.hasStrictDerivAt.eventually_left_inverse hdn

/-- The analytic multiplier of the normalized inverse near infinity.
The coefficient of its linear term is retained explicitly. -/
theorem exists_inverse_multiplier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
      HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ * B t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨g, hga, hg0, hgd, hright, hleft⟩ := exists_inverse_reciprocalCoordinate p hp
  let r : ℂ → ℂ := fun t => (p.reverse.eval (g t)) ^ ((p.natDegree : ℂ)⁻¹)
  let B : ℂ → ℂ := fun t => (r t)⁻¹
  have hr0 : r 0 = 1 := by simp [r, hg0, reverse_eval_zero p hp]
  have hqa : AnalyticAt ℂ (fun t => p.reverse.eval (g t)) 0 :=
    (AnalyticOnNhd.eval_polynomial p.reverse (g 0) (Set.mem_univ _)).comp hga
  have hra : AnalyticAt ℂ r 0 := hqa.cpow analyticAt_const
    (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
  have hba : AnalyticAt ℂ B 0 := hra.inv (by rw [hr0]; exact one_ne_zero)
  have hqderiv : p.reverse.derivative.eval 0 = p.nextCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [coeff_one_reverse]
  have hrderiv : HasStrictDerivAt r (p.nextCoeff / p.natDegree) 0 := by
    have h := ((p.reverse.hasStrictDerivAt (g 0)).comp 0 hgd).cpow_const
      (c := (p.natDegree : ℂ)⁻¹)
      (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
    simpa [r, hg0, reverse_eval_zero p hp, hqderiv, div_eq_mul_inv, mul_comm] using! h
  have hbderiv : HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 := by
    simpa [B, hr0, Pi.div_apply, one_div] using!
      (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hrderiv
        (by rw [hr0]; exact one_ne_zero)
  refine ⟨B, hba, by simp [B, hr0], hbderiv, ?_⟩
  have hrnonzero : ∀ᶠ t in 𝓝 (0 : ℂ), r t ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hr0]; exact one_ne_zero)
  filter_upwards [hright, hrnonzero] with t ht hr ht0
  have hg : g t ≠ 0 := by
    intro hgz
    rw [hgz, reciprocalCoordinate_zero] at ht
    exact ht0 ht.symm
  have hgt : g t / r t = t := ht
  have hgt' : t⁻¹ * B t = (g t)⁻¹ := by
    dsimp [B]
    calc
      t⁻¹ * (r t)⁻¹ = (g t / r t)⁻¹ * (r t)⁻¹ := congrArg (fun z : ℂ => z⁻¹ * (r t)⁻¹) hgt.symm
      _ = (g t)⁻¹ := by rw [inv_div]; field_simp
  rw [hgt', reciprocalCoordinate_power p hn (g t) hg, ht]

/-- Centering removes the constant term of the exterior inverse. This
analytic remainder identity implies f(w)=w+O(1/w) near infinity. -/
theorem exists_centered_inverse_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ + t * A t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨B, hBa, hB0, hBd, hpower⟩ := exists_inverse_multiplier p hp hn
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hBderiv : deriv B 0 = 0 := by
    rw [hBd.hasDerivAt.deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := hBa.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hpower, hA] with t ht hBt ht0
  have hexp : B t = 1 + t ^ 2 * A t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hB0, hBderiv] using hBt
  have harg : t⁻¹ * B t = t⁻¹ + t * A t := by
    rw [hexp]
    field_simp
  rw [← harg]
  exact ht ht0

end EHP
end
end

-- ===== EHP.ExteriorGerm =====


section

noncomputable section

open Polynomial Filter Metric Asymptotics
open scoped Topology

namespace EHP

def inverseFromRemainder (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  w + w⁻¹ * A w⁻¹

theorem inverseFromRemainder_analyticAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) : AnalyticAt ℂ (inverseFromRemainder A) w := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  exact analyticAt_id.add (hi.mul (hA.comp hi))

theorem inverseFromRemainder_hasStrictDerivAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) :
    HasStrictDerivAt (inverseFromRemainder A)
      (1 + (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) w := by
  have hi := hasStrictDerivAt_inv hw
  convert! (hasStrictDerivAt_id w).add (hi.mul (hA.hasStrictDerivAt.comp w hi)) using 1
  simp only [inv_pow, Function.comp_apply]
  ring

theorem inverseFromRemainder_injective_at_infinity (A : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) :
    ∃ R : ℝ, 0 < R ∧ Set.InjOn (inverseFromRemainder A) {w | R ≤ ‖w‖} := by
  let G : ℂ → ℂ := fun t => t / (1 + t ^ 2 * A t)
  have hG : HasStrictDerivAt G 1 0 := by
    simpa [G] using! (hasStrictDerivAt_id (0 : ℂ)).fun_div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add
        (((hasStrictDerivAt_id (0 : ℂ)).pow 2).mul hA.hasStrictDerivAt)) (by simp)
  let H := hG.localInverse G 1 0 one_ne_zero
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), H (G t) = t := hG.eventually_left_inverse one_ne_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp (hi.eventually hleft)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw v hv heq
  change max R 1 ≤ ‖w‖ at hw
  change max R 1 ≤ ‖v‖ at hv
  have hw0 : w ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hw
    linarith [le_max_right R 1]
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hv
    linarith [le_max_right R 1]
  have hfactor (z : ℂ) (hz : z ≠ 0) :
      inverseFromRemainder A z = z * (1 + (z⁻¹)^2 * A z⁻¹) := by
    dsimp only [inverseFromRemainder]
    field_simp
  have hGinv (z : ℂ) (hz : z ≠ 0) :
      G z⁻¹ = (inverseFromRemainder A z)⁻¹ := by
    rw [hfactor z hz, mul_inv_rev]
    simp only [G, div_eq_mul_inv, mul_comm]
  apply inv_injective
  calc
    w⁻¹ = H (G w⁻¹) := (hR ((le_max_left R 1).trans hw)).symm
    _ = H (G v⁻¹) := by rw [hGinv w hw0, hGinv v hv0, heq]
    _ = v⁻¹ := hR ((le_max_left R 1).trans hv)

/-- Both asymptotic estimates are uniform in direction; the filter is the
complement of bounded subsets of the complex plane. -/
theorem inverseFromRemainder_asymptotics (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    (fun w => inverseFromRemainder A w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromRemainder A) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hAa := hA.continuousAt.tendsto.comp hi
  have hAd := hA.deriv.continuousAt.tendsto.comp hi
  constructor
  · have h := (isBigO_refl (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ)).mul (hAa.isBigO_one ℂ)
    simpa [inverseFromRemainder] using h
  · have hc : Tendsto (fun w : ℂ => -(A w⁻¹ + w⁻¹ * deriv A w⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (-A 0)) := by
      simpa using (hAa.add (hi.mul hAd)).neg
    have h := (isBigO_refl (fun w : ℂ => (w⁻¹)^2) (Bornology.cobounded ℂ)).mul
      (hc.isBigO_one ℂ)
    have heq : (fun w => deriv (inverseFromRemainder A) w - 1) =ᶠ[Bornology.cobounded ℂ]
        (fun w => (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) := by
      have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
        eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
      filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hzero
      rw [(inverseFromRemainder_hasStrictDerivAt A w hzero hw).hasDerivAt.deriv]
      ring
    exact (h.congr' heq.symm (Filter.Eventually.of_forall fun w => mul_one _))

/-- An actual centered inverse near infinity, with the derivative error
needed to integrate the unbounded ends of an inverse line. -/
theorem exists_centered_exterior_inverse (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ f : ℂ → ℂ,
      (∃ R : ℝ, 0 < R ∧ Set.InjOn f {w | R ≤ ‖w‖}) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, p.eval (f w) = w ^ p.natDegree) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ f w) ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hA, hpower⟩ := exists_centered_inverse_remainder p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  refine ⟨inverseFromRemainder A, inverseFromRemainder_injective_at_infinity A hA,
    ?_, ?_, (inverseFromRemainder_asymptotics A hA).1,
    (inverseFromRemainder_asymptotics A hA).2⟩
  · filter_upwards [hi.eventually hpower, hne] with w hw hw0
    simpa [inverseFromRemainder] using hw (inv_ne_zero hw0)
  · filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hw0
    exact inverseFromRemainder_analyticAt A w hw0 hw

end EHP
end
end

-- ===== EHP.PowerLine =====


section

noncomputable section

open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

namespace EHP

theorem im_eq_zero_iff_sq_eq_norm_sq (z : ℂ) :
    z.im = 0 ↔ z ^ 2 = (‖z‖ : ℂ) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    nlinarith [Complex.sq_norm_sub_sq_re z]
  constructor
  · intro hz
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hz]
      nlinarith
    · simp [pow_two, hz]
  · intro hz
    have hr := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hr
    nlinarith [sq_nonneg z.im]

def radialSegment (u : ℂ) (R : ℝ) : Set ℂ :=
  (fun r : ℝ => u * (r : ℂ)) '' Set.Icc 0 R

theorem radialSegment_length (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    μH[1] (radialSegment u R) = ENNReal.ofReal R := by
  have hi : Isometry (fun r : ℝ => u * (r : ℂ)) := by
    apply isometry_iff_dist_eq.mpr
    intro r s
    simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [radialSegment, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  simp [hausdorffMeasure_real, Real.volume_Icc]

theorem radialSegments_inter_subset_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (R : ℝ) : radialSegment u R ∩ radialSegment v R ⊆ {0} := by
  rintro z ⟨⟨r, hr, rfl⟩, s, hs, heq⟩
  have hrs : s = r := by
    have h := congrArg norm heq
    simpa [norm_mul, hu, hv, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using h
  subst s
  by_cases hr0 : r = 0
  · simp [hr0]
  · exfalso
    exact huv ((mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr0) heq).symm)

/-- The target truncation for a power map equals a union of its 2n radial
segments. This uses the target segment, not a different source cutoff. -/
theorem power_line_truncation_eq (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
      ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ), radialSegment u R := by
  have hn2 : 0 < 2 * n := by omega
  ext z
  constructor
  · rintro ⟨t, ht, hzt⟩
    change (t : ℂ) = z ^ n at hzt
    by_cases hz0 : z = 0
    · subst z
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [mem_nthRootsFinset hn2]
      · exact ⟨0, ⟨le_rfl, hR⟩, by simp⟩
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have him : (z ^ n).im = 0 := by rw [← hzt]; simp
      have hsq := (im_eq_zero_iff_sq_eq_norm_sq (z ^ n)).mp him
      have hu : (z / (‖z‖ : ℂ)) ^ (2 * n) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnz))]
        simpa only [norm_pow, Complex.ofReal_pow, pow_mul, Nat.mul_comm] using hsq
      have hbound : ‖z‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ hn.ne' hR
        have hnorm : ‖z‖ ^ n = |t| := by
          simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hzt.symm
        rw [hnorm]
        exact abs_le.mpr ht
      refine Set.mem_iUnion.mpr ⟨z / (‖z‖ : ℂ),
        Set.mem_iUnion.mpr ⟨(mem_nthRootsFinset hn2 1).mpr hu,
          ‖z‖, ⟨norm_nonneg _, hbound⟩, ?_⟩⟩
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hnz)
  · intro hz
    obtain ⟨u, hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hz |>.imp fun u h => Set.mem_iUnion.mp h
    have hupow : u ^ (2 * n) = 1 := (mem_nthRootsFinset hn2 1).mp hu
    have hunorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hupow hn2.ne'
    have hreal : (u ^ n).im = 0 := by
      apply (im_eq_zero_iff_sq_eq_norm_sq _).mpr
      simpa [norm_pow, hunorm, ← pow_mul, Nat.mul_comm] using hupow
    have him : ((u * (r : ℂ)) ^ n).im = 0 := by
      simp [mul_pow, Complex.mul_im, ← Complex.ofReal_pow, hreal]
    refine ⟨((u * (r : ℂ)) ^ n).re, ?_, Complex.ext (by simp) (by simpa using him.symm)⟩
    apply abs_le.mp
    calc
      |((u * (r : ℂ)) ^ n).re| ≤ ‖(u * (r : ℂ)) ^ n‖ := Complex.abs_re_le_norm _
      _ = r ^ n := by simp [norm_pow, hunorm, abs_of_nonneg hr.1]
      _ ≤ R ^ n := pow_le_pow_left₀ hr.1 hr.2 n

/-- Exact normalization of the truncated power-map inverse line. -/
theorem power_line_truncation_length (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        ENNReal.ofReal ((2 : ℝ) * n * R) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn R hR]
  rw [measure_biUnion_finset₀]
  · calc
      ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), μH[1] (radialSegment u R)
          = ∑ _u ∈ nthRootsFinset (2 * n) (1 : ℂ), ENNReal.ofReal R := by
              apply Finset.sum_congr rfl
              intro u hu
              exact radialSegment_length u (hunit u hu) R
      _ = (2 * n) • ENNReal.ofReal R := by
        rw [Finset.sum_const, (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset]
      _ = ENNReal.ofReal ((2 : ℝ) * n * R) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
  · intro u hu v hv huv
    exact measure_mono_null (radialSegments_inter_subset_zero u v (hunit u hu) (hunit v hv) huv R)
      (measure_singleton 0)
  · intro u hu
    apply MeasurableSet.nullMeasurableSet
    exact (isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)).measurableSet

end EHP
end
end

-- ===== EHP.ExteriorSheets =====


section

noncomputable section

open Polynomial Filter Metric
open scoped Topology

namespace EHP

/-- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]

/-- The full inverse image of a sufficiently distant target point is
covered by the normalized inverse, in all directions simultaneously. -/
theorem exterior_inverse_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = ‖p.eval z‖ := by
      simpa only [norm_pow] using congrArg norm hw
    have hwr : R ≤ ‖w‖ := le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) (by rwa [hnorm])
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f R hR hinj hpower w hwr] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    refine ⟨u * w, ?_, hzu⟩
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    simpa [norm_mul, hunorm] using hwr
  · rintro ⟨w, hw, rfl⟩
    change R ^ p.natDegree ≤ ‖p.eval (f w)‖
    rw [hpower w hw, norm_pow]
    exact pow_le_pow_left₀ hR.le hw p.natDegree

/-- All normalization and covering properties are available beyond one
common radius, together with the analytic inverse and its error bounds. -/
theorem exists_centered_exterior_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧
      Set.InjOn f {w | R ≤ ‖w‖} ∧
      (∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree) ∧
      {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨f, ⟨R₀, hR₀, hinj⟩, hpower, hanalytic, hO, hO'⟩ :=
    exists_centered_exterior_inverse p hp hn hcenter
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hanalytic.and hpower)
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hinjR : Set.InjOn f {w | R ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact (le_max_left R₀ R₁).trans hw
  have hall : ∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hR₁ ((le_max_right _ _).trans hw)
  exact ⟨f, R, hR, hinjR, hall,
    exterior_inverse_image p hn f R hR hinjR (fun w hw => (hall w hw).2), hO, hO'⟩

end EHP
end
end

-- ===== EHP.RayLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem map_real_isometry_restrict (e : ℝ → ℂ) (he : Isometry e) (S : Set ℝ) :
    Measure.map e (volume.restrict S) = (μH[1] : Measure ℂ).restrict (e '' S) := by
  ext A hA
  rw [Measure.map_apply he.continuous.measurable hA,
    Measure.restrict_apply (he.continuous.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real,
    ← he.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩

theorem isometry_unit_ray (u : ℂ) (hu : ‖u‖ = 1) :
    Isometry (fun r : ℝ => u * (r : ℂ)) := by
  apply isometry_iff_dist_eq.mpr
  intro r s
  simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- Exact length of a conformal image of a finite radial segment. -/
theorem length_image_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (a b : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (ha : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), AnalyticAt ℂ f z)
    (hd : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), deriv f z ≠ 0) :
    μH[1] ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) =
      ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  let e : ℝ → ℂ := fun r => u * (r : ℂ)
  have he : Isometry e := isometry_unit_ray u hu
  have hS : IsCompact (e '' Set.Icc a b) := isCompact_Icc.image he.continuous
  have hfinite : μH[1] (e '' Set.Icc a b) < ⊤ := by
    rw [he.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have h := hausdorffMeasure_image_eq_lintegral_deriv f (deriv f) _ hS hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map e (volume.restrict (Set.Icc a b))) =
        ∫⁻ r in Set.Icc a b, (‖deriv f (e r)‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm he.continuous.measurable
  rw [← map_real_isometry_restrict e he, hmap, Set.image_image] at h
  exact h

end EHP
end
end

-- ===== EHP.CroftonArc =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im

def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)

theorem projection_count_image (g : ℝ → ℂ) (S : Set ℝ) (hg : Set.InjOn g S) (θ h : ℝ) :
    curveIntersectionCount (g '' S) θ h = realFiberCount (normalProjection θ ∘ g) S h := by
  have heq : {z : ℂ | z ∈ g '' S ∧ normalProjection θ z = h} =
      g '' {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hz⟩
  unfold curveIntersectionCount realFiberCount
  rw [heq, (hg.mono (fun x hx => hx.1)).encard_image]
  rfl

theorem hasStrictDerivAt_im_comp_ofReal {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d (x : ℂ)) :
    HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
  have A : HasStrictFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM x :=
    Complex.ofRealCLM.hasStrictFDerivAt
  have B : HasStrictFDerivAt f
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (Complex.ofRealCLM x) := hf.hasStrictFDerivAt.restrictScalars ℝ
  have C : HasStrictFDerivAt Complex.im Complex.imCLM (f (Complex.ofRealCLM x)) :=
    Complex.imCLM.hasStrictFDerivAt
  simpa using (C.comp x (B.comp x A)).hasStrictDerivAt

/-- The integrated number of intersections of one analytic arc with
parallel lines equals the integral of its absolute projection speed. -/
theorem projection_count_integral (f : ℂ → ℂ) (a b θ : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) (Set.Icc a b) := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) (Set.Icc a b) hgi]
  apply real_area_formula _ _ _ measurableSet_Icc hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))

/-- Cauchy--Crofton for an injective analytic arc, with unoriented lines.
Tangencies are included via the real area formula. -/
theorem crofton_analytic_arc (f : ℂ → ℂ) (a b : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) := by
  have hm : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  have hlength : μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) =
      ∫⁻ t in Set.Icc a b, (‖deriv f t‖₊ : ℝ≥0∞) := by
    simpa only [one_mul] using length_image_ray_segment f 1 (by simp) a b
      (by simpa only [one_mul] using hinj)
      (by simpa only [one_mul] using ha)
      (by simpa only [one_mul] using hd)
  simp_rw [projection_count_integral f a b _ hinj ha]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), hlength]

end EHP
end
end

-- ===== EHP.CroftonPieces =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem projection_count_integral_on (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
      ∫⁻ t in S, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) S hgi]
  apply real_area_formula _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))

theorem projection_count_aemeasurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount ((fun t : ℝ => f t) '' S) θ) volume := by
  have hgi : Set.InjOn (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  have heq : curveIntersectionCount ((fun t : ℝ => f t) '' S) θ =
      realFiberCount (normalProjection θ ∘ (fun t : ℝ => f t)) S :=
    funext (projection_count_image (fun t : ℝ => f t) S hgi θ)
  rw [heq]
  apply realFiberCount_aemeasurable _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))

theorem projection_integral_measurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) := by
  simp_rw [projection_count_integral_on f S hS hinj ha]
  apply Measurable.lintegral_prod_right
  have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
    (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
  unfold normalProjection Function.uncurry
  fun_prop

theorem length_image_real_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    μH[1] ((fun t : ℝ => f t) '' S) = ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc a b
  let A : Set ℂ := Complex.ofReal '' S
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] K < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hA : MeasurableSet A := hS.image_of_continuousOn_injOn
    Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
  have hAK : A ⊆ K := Set.image_mono hsub
  have h := hausdorffMeasure_image_inter_eq_lintegral_deriv f (deriv f) K hK hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd A hA
  rw [Set.inter_eq_self_of_subset_left hAK] at h
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map Complex.ofReal (volume.restrict S)) =
        ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm Complex.continuous_ofReal.measurable
  rw [← map_ofReal_restrict S, hmap, Set.image_image] at h
  exact h

/-- Crofton is valid on arbitrary Borel portions of an analytic arc;
this version can be summed over disjoint chart partitions. -/
theorem crofton_analytic_arc_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' S) := by
  have hiS := hinj.mono (Set.image_mono hsub)
  have haS : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z :=
    fun z hz => ha z (Set.image_mono hsub hz)
  have hm : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  simp_rw [projection_count_integral_on f S hS hiS haS]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), length_image_real_subset f a b S hS hsub hinj ha hd]

end EHP
end
end

-- ===== EHP.CroftonUnion =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem curveIntersectionCount_iUnion (S : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) (θ h : ℝ) :
    curveIntersectionCount (⋃ i, S i) θ h = ∑' i, curveIntersectionCount (S i) θ h := by
  let T : ℕ → Set ℂ := fun i => {z | z ∈ S i ∧ normalProjection θ z = h}
  have heq : {z : ℂ | z ∈ ⋃ i, S i ∧ normalProjection θ z = h} = ⋃ i, T i := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, T]
    aesop
  have hpair : Set.univ.PairwiseDisjoint T := by
    intro i hi j hj hij
    exact (hdis hij).mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, ← ENNReal.tsum_set_one,
    ENNReal.tsum_biUnion (f := fun _ : ℂ => (1 : ℝ≥0∞)) hpair]
  simp only [ENNReal.tsum_set_one, T]

/-- Disjoint Borel chart pieces can be summed without counting an arc
more than once. Measurability is required in both integrations. -/
theorem crofton_disjoint_union (S : ℕ → Set ℂ)
    (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcount : ∀ i θ, AEMeasurable (curveIntersectionCount (S i) θ) volume)
    (houter : ∀ i, Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h))
    (hcrofton : ∀ i, (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S i) θ h) = 2 * μH[1] (S i)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (⋃ i, S i) θ h) = 2 * μH[1] (⋃ i, S i) := by
  simp_rw [curveIntersectionCount_iUnion S hdis]
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, ∑' i, curveIntersectionCount (S i) θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h :=
    lintegral_tsum (fun i => hcount i θ)
  simp_rw [hinner]
  rw [lintegral_tsum (fun i => (houter i).aemeasurable)]
  simp_rw [hcrofton]
  rw [ENNReal.tsum_mul_left, measure_iUnion hdis hS]

/-- A countable exceptional set does not change the integrated slice count. -/
theorem projection_integral_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ D) θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount S θ h := by
  apply lintegral_congr_ae
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩

theorem crofton_union_countable (S D : Set ℂ) (hD : D.Countable)
    (h : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S ∪ D) θ h) = 2 * μH[1] (S ∪ D) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  simp_rw [projection_integral_union_countable S D hD]
  have hnull := hD.measure_zero (μH[1] : Measure ℂ)
  have heq : μH[1] (S ∪ D) = μH[1] S :=
    le_antisymm ((measure_union_le S D).trans_eq (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [h, heq]

end EHP
end
end

-- ===== EHP.AnalyticArcCover =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- A compact injective arc given by a holomorphic coordinate. -/
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
  analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0

def AnalyticArc.param (A : AnalyticArc) (t : ℝ) : ℂ := A.map t

def AnalyticArc.trace (A : AnalyticArc) : Set ℂ := A.param '' Set.Icc A.left A.right

theorem AnalyticArc.continuousOn_param (A : AnalyticArc) :
    ContinuousOn A.param (Set.Icc A.left A.right) := by
  intro t ht
  have h : ContinuousAt (fun r : ℝ => A.map (r : ℂ)) t :=
    (A.analytic t ⟨t, ht, rfl⟩).continuousAt.comp
      (f := fun r : ℝ => (r : ℂ)) (x := t) Complex.continuous_ofReal.continuousAt
  exact h.continuousWithinAt

theorem AnalyticArc.isCompact_trace (A : AnalyticArc) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn A.continuousOn_param

/-- Every Borel subset of an arc is the image of a Borel set of parameters. -/
theorem AnalyticArc.borel_subset_representation (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Set.Icc A.left A.right ∧ A.param '' T = S := by
  classical
  let I := Set.Icc A.left A.right
  let g : ℝ → ℂ := I.piecewise A.param (fun _ => 0)
  have hgm : Measurable g := A.continuousOn_param.measurable_piecewise
    continuous_const.continuousOn measurableSet_Icc
  let T := I ∩ g ⁻¹' S
  have hTm : MeasurableSet T := measurableSet_Icc.inter (hgm hS)
  refine ⟨T, hTm, Set.inter_subset_left, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hh := ht.2
    simpa [g, Set.mem_preimage, ht.1] using hh
  · intro hz
    obtain ⟨t, ht, rfl⟩ := hsub hz
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    simpa [g, Set.mem_preimage, I, ht] using hz

theorem AnalyticArc.crofton_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    (∀ θ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        curveIntersectionCount S θ h) = 2 * μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (Set.image_mono hTI)
  have hanT : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (Set.image_mono hTI hz)
  rw [← hT]
  exact ⟨projection_count_aemeasurable A.map T hTm hinjT hanT,
    projection_integral_measurable A.map T hTm hinjT hanT,
    crofton_analytic_arc_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero⟩

/-- Countably many analytic charts suffice; intersections of chart images
are removed before their contributions are added. -/
theorem crofton_of_countable_analytic_cover (S : Set ℂ) (hS : MeasurableSet S)
    (A : ℕ → AnalyticArc) (hcover : S ⊆ ⋃ i, (A i).trace) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have h := crofton_disjoint_union T hTm hdis (fun i => (hdata i).1)
    (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  simpa only [heq] using h

end EHP
end
end

-- ===== EHP.PolynomialLineCharts =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

theorem inverse_chart_analytic (p : ℂ[X]) (hn : 0 < p.natDegree)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = p.eval)
    (w : ℂ) (hw : w ∈ e.target) (hcv : w ∉ criticalValues p) :
    AnalyticAt ℂ e.symm w := by
  let V := e.target ∩ (criticalValues p)ᶜ
  have hV : IsOpen V := e.open_target.inter (criticalValues_finite p hn).isClosed.isOpen_compl
  apply DifferentiableOn.analyticAt (s := V) _ (hV.mem_nhds ⟨hw, hcv⟩)
  intro v hv
  exact (inverse_chart_hasStrictDerivAt p e he v hv.1 hv.2).hasDerivAt.differentiableAt.differentiableWithinAt

/-- Near every point lying over a regular real value, the inverse real
line is contained in a compact injective analytic arc. -/
theorem exists_regular_inverse_line_arc (p : ℂ[X]) (hn : 0 < p.natDegree)
    (z : ℂ) (hz : (p.eval z).im = 0) (hcv : p.eval z ∉ criticalValues p) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace := by
  have hd : p.derivative.eval z ≠ 0 := fun hzero => hcv ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  let e := hf.toOpenPartialHomeomorph p.eval
  have he : (e : ℂ → ℂ) = p.eval := rfl
  have hzsource : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hztarget : p.eval z ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target
  have hnhds : e.target ∩ (criticalValues p)ᶜ ∈ 𝓝 (p.eval z) :=
    Filter.inter_mem (e.open_target.mem_nhds hztarget)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hcv)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hzreal : (((p.eval z).re : ℝ) : ℂ) = p.eval z :=
    Complex.ext (by simp) (by simpa using hz.symm)
  let a := (p.eval z).re - r
  let b := (p.eval z).re + r
  have hinterval : Complex.ofReal '' Set.Icc a b ⊆ e.target ∩ (criticalValues p)ᶜ := by
    rintro w ⟨t, ht, rfl⟩
    apply hball
    change dist (t : ℂ) (p.eval z) ≤ r
    rw [← hzreal]
    simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  let A : AnalyticArc := {
    map := e.symm
    left := a
    right := b
    injective := e.symm.injOn.mono (fun w hw => (hinterval hw).1)
    analytic := fun w hw => inverse_chart_analytic p hn e he w (hinterval hw).1 (hinterval hw).2
    derivative_ne_zero := by
      intro w hw
      rw [(inverse_chart_hasStrictDerivAt p e he w (hinterval hw).1 (hinterval hw).2).hasDerivAt.deriv]
      apply inv_ne_zero
      intro hzero
      apply (hinterval hw).2
      refine ⟨e.symm w, hzero, ?_⟩
      exact (congrFun he.symm _).trans (e.right_inv (hinterval hw).1)
  }
  let U := e.source ∩ p.eval ⁻¹' ball (p.eval z) r
  have hU : IsOpen U := e.open_source.inter (isOpen_ball.preimage p.continuous)
  refine ⟨A, U, hU, ⟨hzsource, by simpa using hr⟩, ?_⟩
  intro w hw
  have hwreal : (((p.eval w).re : ℝ) : ℂ) = p.eval w :=
    Complex.ext (by simp) (by simpa using hw.2.symm)
  have hdist : dist (p.eval w) (p.eval z) = |(p.eval w).re - (p.eval z).re| := by
    calc
      dist (p.eval w) (p.eval z) =
          dist (((p.eval w).re : ℝ) : ℂ) (((p.eval z).re : ℝ) : ℂ) :=
        congrArg₂ dist hwreal.symm hzreal.symm
      _ = _ := by simp [dist_eq_norm, ← Complex.ofReal_sub]
  have hwr : |(p.eval w).re - (p.eval z).re| < r := by
    simpa only [Set.mem_preimage, Metric.mem_ball, hdist] using hw.1.2
  refine ⟨(p.eval w).re, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hwr).1]
  · linarith [(abs_lt.mp hwr).2]
  · change e.symm (((p.eval w).re : ℝ) : ℂ) = w
    rw [hwreal]
    simpa only [he] using e.left_inv hw.1.1

end EHP
end
end

-- ===== EHP.EndIntegrals =====


section

noncomputable section

open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem tendsto_unit_ray_cobounded (u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => u * (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_mul, hu, Real.norm_eq_abs] using
    (show Tendsto (fun r : ℝ => ‖r‖) atTop atTop from tendsto_norm_atTop_atTop)

/-- The error in the speed on each ray inherits the quadratic decay of
the complex derivative. -/
theorem ray_speed_error_isBigO (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with r hr
  calc
    ‖‖deriv f (u * (r : ℂ))‖ - 1‖ ≤ ‖deriv f (u * (r : ℂ)) - 1‖ := by
      simpa only [Real.norm_eq_abs, norm_one] using abs_norm_sub_norm_le (deriv f (u * (r : ℂ))) 1
    _ ≤ C * ‖((u * (r : ℂ))⁻¹)^2‖ := hr
    _ = C * ‖(r⁻¹)^2‖ := by simp [norm_pow, norm_inv, hu]

/-- The correction to the straight-ray speed is integrable at infinity. -/
theorem ray_speed_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) atTop := by
  have hmeas : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).norm).sub measurable_const
  have hcomparison : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  exact (ray_speed_error_isBigO f hO u hu).integrableAtFilter
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcomparison

/-- At every sufficiently distant starting point the integral of the
speed correction has a finite real limit. -/
theorem ray_speed_correction_limit (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp (ray_speed_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint : IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) :=
    hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi a
    (hint.mono_set Set.Ioi_subset_Ici_self) tendsto_id⟩

end EHP
end
end

-- ===== EHP.LineLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Inverse images of compact subsets of a real line have finite length,
even when the line passes through a multiple critical value. -/
theorem inverse_real_compact_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hreal : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' K) < ⊤ := by
  apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage hK).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  let S := (fun z : ℂ => z ^ m) ⁻¹' (Complex.ofReal '' Set.Icc (-1) 1)
  have hfinite : μH[1] S < ⊤ := by
    have h := power_line_truncation_length m hm 1 (by norm_num)
    simp only [one_pow] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨U, hU, hUfinite⟩ := finiteAtFilter_preimage_of_nonzero_derivative
    φ ζ b hφ hb S hfinite
  refine ⟨U, ?_, hUfinite⟩
  rw [mem_nhdsWithin_iff_eventually] at hU ⊢
  have hbound : ∀ᶠ z in 𝓝 ζ, ‖φ z‖ < 1 :=
    hφ.hasDerivAt.continuousAt.norm.eventually (gt_mem_nhds (by simp [hφ0]))
  filter_upwards [hU, hbound] with z hz hzbound
  intro hzK
  apply hz
  have him : (φ z ^ m).im = 0 := by
    have h := congrArg Complex.im (hnormal z)
    simp only [Complex.add_im, hreal _ hzK, hreal _ hζ] at h
    linarith
  refine ⟨(φ z ^ m).re, ?_, ?_⟩
  · apply abs_le.mp
    calc
      |(φ z ^ m).re| ≤ ‖φ z ^ m‖ := Complex.abs_re_le_norm _
      _ = ‖φ z‖ ^ m := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hzbound.le
  · exact Complex.ext (by simp) (by simpa using him.symm)

theorem inverse_line_segment_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) : μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b)) < ⊤ := by
  apply inverse_real_compact_length_lt_top p hn _
    (isCompact_Icc.image Complex.continuous_ofReal)
  rintro w ⟨t, ht, rfl⟩
  simp

/-- The inverse-image length with precisely the target segment used to
define the deficit, expressed in a real parameter. -/
theorem inverse_line_segment_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) :
    μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b)) =
      ∫⁻ t in Set.Icc a b, inverseSpeed p (t : ℂ) := by
  have hfinite : μH[1] (Complex.ofReal '' Set.Icc a b) < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  rw [inverse_length_compact p hn _ (isCompact_Icc.image Complex.continuous_ofReal) hfinite,
    ← map_ofReal_restrict]
  exact lintegral_map (inverseSpeed_measurable p hn) Complex.continuous_ofReal.measurable

end EHP
end
end

-- ===== EHP.LineEnds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem mem_real_symmetric_segment (z : ℂ) (T : ℝ) :
    z ∈ Complex.ofReal '' Set.Icc (-T) T ↔ z.im = 0 ∧ ‖z‖ ≤ T := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using (abs_le.mpr hr)⟩
  · rintro ⟨him, hnorm⟩
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using him.symm)
    refine ⟨z.re, ?_, hz⟩
    apply abs_le.mp
    have hnormeq : |z.re| = ‖z‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using congrArg norm hz
    exact hnormeq.le.trans hnorm

theorem power_line_shell (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(b ^ n)) (b ^ n))) ∩
      {w | a ≤ ‖w‖} =
        ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ),
          (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b := by
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn b (ha.trans hab)]
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨?_, hr.2⟩, rfl⟩⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg hr.1] using hza
  · intro hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine ⟨Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨ha.trans hr.1, hr.2⟩, rfl⟩⟩, ?_⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg (ha.trans hr.1)] using hr.1

def inverseLineTruncation (p : ℂ[X]) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))

theorem mem_inverseLineTruncation (p : ℂ[X]) (R : ℝ) (z : ℂ) :
    z ∈ inverseLineTruncation p R ↔ (p.eval z).im = 0 ∧ ‖p.eval z‖ ≤ R ^ p.natDegree :=
  mem_real_symmetric_segment (p.eval z) _

/-- A larger truncation is the bounded core together with the conformal
images of the 2n straight radial segments. -/
theorem inverse_line_core_and_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    inverseLineTruncation p b = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
  have hshell := power_line_shell p.natDegree hn a b ha.le hab
  have himage : f '' (((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(b ^ p.natDegree)) (b ^ p.natDegree))) ∩
      {w | a ≤ ‖w‖}) =
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
    rw [hshell]
    simp only [Set.image_iUnion, Set.image_image]
  rw [← himage]
  ext z
  constructor
  · intro hz
    by_cases hza : z ∈ inverseLineTruncation p a
    · exact Or.inl hza
    · right
      have hzb := (mem_inverseLineTruncation p b z).mp hz
      have hlarge : a ^ p.natDegree ≤ ‖p.eval z‖ := by
        have : ¬ ‖p.eval z‖ ≤ a ^ p.natDegree := fun h =>
          hza ((mem_inverseLineTruncation p a z).mpr ⟨hzb.1, h⟩)
        exact (lt_of_not_ge this).le
      have hzimage : z ∈ f '' {w | a ≤ ‖w‖} := by
        rw [← exterior_inverse_image p hn f a ha hinj hpower]
        exact hlarge
      obtain ⟨w, hw, rfl⟩ := hzimage
      refine ⟨w, ⟨?_, hw⟩, rfl⟩
      change w ^ p.natDegree ∈ Complex.ofReal '' Set.Icc _ _
      rw [← hpower w hw]
      exact hz
  · rintro (hz | ⟨w, ⟨hwline, hwa⟩, rfl⟩)
    · rw [mem_inverseLineTruncation] at hz ⊢
      exact ⟨hz.1, hz.2.trans (pow_le_pow_left₀ ha.le hab p.natDegree)⟩
    · change p.eval (f w) ∈ Complex.ofReal '' Set.Icc _ _
      rw [hpower w hwa]
      exact hwline

end EHP
end
end

-- ===== EHP.EndLengths =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem image_ray_segments_disjoint (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Icc a b) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hss : 0 < s := ha.trans_le hs.1
  have heq : u * (r : ℂ) = v * (s : ℂ) := hinj
    (by simpa [norm_mul, hu, abs_of_pos hrr] using hr.1)
    (by simpa [norm_mul, hv, abs_of_pos hss] using hs.1) (hzr.trans hzs.symm)
  have hrs : r = s := by
    simpa [norm_mul, hu, hv, abs_of_pos hrr, abs_of_pos hss] using congrArg norm heq
  subst s
  exact huv (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hrr.ne') heq)

theorem core_inter_end_subset_endpoint (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    inverseLineTruncation p a ∩ ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) ⊆
      {f (u * (a : ℂ))} := by
  rintro z ⟨hz, r, hr, rfl⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos hrr] using hr.1
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos hrr] using hnorm
  have hra : r = a := le_antisymm (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow) hr.1
  simp [hra]

/-- Additivity across all ends, with the core/end boundary counted only
once. The equality is for geometric Hausdorff measure. -/
theorem inverse_line_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    μH[1] (inverseLineTruncation p b) = μH[1] (inverseLineTruncation p a) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hcf : ContinuousAt (fun t : ℝ => f (u * (t : ℂ))) r :=
      (hanalytic _ (hbound u hu r hr)).continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hcf.continuousWithinAt
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hdis : AEDisjoint (μH[1] : Measure ℂ) (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    apply measure_mono_null (t := (fun u => f (u * (a : ℂ))) '' (U : Set ℂ))
    · rintro z ⟨hz, hze⟩
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
      obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
      have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
      exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
    · exact (U.finite_toSet.image _).measure_zero _
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower,
    measure_union₀ hmeas.nullMeasurableSet hdis,
    measure_biUnion_finset hpair (fun u hu => (hcompact u hu).measurableSet)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply length_image_ray_segment f u (hunit u hu) a b
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
  · rintro z ⟨r, hr, rfl⟩
    exact hderiv _ (hbound u hu r hr)

/-- The real-valued version is obtained only after proving finiteness of
the full inverse length; no infinite ENNReal value is silently discarded. -/
theorem inverse_line_real_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (μH[1] (inverseLineTruncation p b)).toReal = (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖ := by
  have heq := inverse_line_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower
  have hfinite := inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree)
  change μH[1] (inverseLineTruncation p b) < ⊤ at hfinite
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hmeas : AEStronglyMeasurable (fun r : ℝ => deriv f (u * (r : ℂ)))
      (volume.restrict (Set.Icc a b)) :=
    ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have hi := integral_norm_eq_lintegral_enorm hmeas
  have hi' : (∫ r in Set.Icc a b, ‖deriv f (u * (r : ℂ))‖) =
      (∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞)).toReal := by
    simpa only [enorm_eq_nnnorm] using hi
  rw [← hi', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end EHP
end
end

-- ===== EHP.DeficitLimit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

/-- After removing the straight-ray contributions, only the integrals
of the speed errors remain. -/
theorem inverse_line_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    2 * p.natDegree * b - (μH[1] (inverseLineTruncation p b)).toReal =
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunorm : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunorm, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hd.norm.continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
        (∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) - (b - a) := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum : (∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
      (∑ u ∈ U, ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) -
        (2 * p.natDegree : ℝ) * (b - a) := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib]
    simp [hcard, nsmul_eq_mul]
    ring
  rw [inverse_line_real_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring

/-- The manuscript's truncation deficit has a finite real limit. This
statement asserts existence, not its sign or a quantitative lower bound. -/
theorem exists_centered_line_deficit_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd0 : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO'.trans_tendsto (by simpa using hi.pow 2)
  have hd1 : Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using hd0.add (tendsto_const_nhds (x := (1 : ℂ)))
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hd1.eventually_ne one_ne_zero)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlimit⟩ := ray_speed_correction_limit f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlimit a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop (max R₀ R₁))).exists
  have hRa : R₀ ≤ a := (le_max_left _ _).trans ha.2
  have hR'a : R₁ ≤ a := (le_max_right _ _).trans ha.2
  have hap : 0 < a := hR₀.trans_le hRa
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact hRa.trans hw
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (hRa.trans hw)).1
  have hdera : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0 := fun w hw => hR₁ (hR'a.trans hw)
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (hRa.trans hw)).2
  let D : ℝ := 2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1)
  have hlimit : Tendsto (fun b : ℝ =>
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) atTop (𝓝 D) :=
    tendsto_const_nhds.sub (tendsto_finsetSum U (fun u hu => (ha.1 u hu).2))
  refine ⟨D, hlimit.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_renormalized_identity p hn f a b hap hab hinja hana hdera hpowa).symm

/-- Translation of the source preserves the length of every truncation,
not just the length of a lemniscate. -/
theorem inverse_line_length_comp_translate (p : ℂ[X]) (c : ℂ) (R : ℝ) :
    μH[1] (inverseLineTruncation (p.comp (X + C c)) R) =
      μH[1] (inverseLineTruncation p R) := by
  have heq : inverseLineTruncation (p.comp (X + C c)) R =
      (fun z : ℂ => z + c) ⁻¹' inverseLineTruncation p R := by
    ext z
    simp [inverseLineTruncation, natDegree_comp_translate, eval_comp]
  have hi : Isometry (fun z : ℂ => z + c) := isometry_add_right c
  have hs : Function.Surjective (fun z : ℂ => z + c) := add_right_surjective c
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

/-- Existence of the finite deficit requires no centering hypothesis. -/
theorem exists_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨D, hD⟩ := exists_centered_line_deficit_limit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨D, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hD

end EHP
end
end

-- ===== EHP.PolynomialCrofton =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

/-- Cauchy--Crofton for every Borel portion of a polynomial inverse real
line. The proof constructs countably many analytic charts and includes
all points above critical values as a finite exceptional set. -/
theorem crofton_polynomial_real_subset (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h := crofton_union_countable G (S ∩ C) hD hgood
  simpa only [heq] using h

/-- The exact Crofton normalization for the target truncations used in
the line deficit. -/
theorem crofton_inverse_line_truncation (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (inverseLineTruncation p R) θ h) =
        2 * μH[1] (inverseLineTruncation p R) := by
  apply crofton_polynomial_real_subset p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1

end EHP
end
end

-- ===== EHP.ProjectionBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

theorem abs_normalProjection_le (θ : ℝ) (z : ℂ) : |normalProjection θ z| ≤ ‖z‖ := by
  have hunit : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, hunit, one_mul])

theorem AnalyticArc.projection_bound_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (Set.image_mono hTI)
  have hanT : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (Set.image_mono hTI hz)
  rw [← hT]
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => A.map t) '' T) θ h) ≤
    μH[1] ((fun t : ℝ => A.map t) '' T)
  rw [projection_count_integral_on A.map T hTm hinjT hanT,
    length_image_real_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero]
  apply lintegral_mono
  intro t
  exact (ENNReal.ofReal_le_ofReal (abs_normalProjection_le θ (deriv A.map t))).trans_eq
    (by simp [enorm_eq_nnnorm])

theorem projection_properties_of_countable_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have hsum (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (T i) θ h := by
    rw [← heq]
    simp_rw [curveIntersectionCount_iUnion T hdis]
    exact lintegral_tsum (fun i => (hdata i).1 θ)
  constructor
  · simp_rw [hsum]
    exact Measurable.tsum (fun i => (hdata i).2.1)
  · intro θ
    rw [hsum, ← heq, measure_iUnion hdis hTm]
    apply ENNReal.tsum_le_tsum
    intro i
    exact (A i).projection_bound_subset (T i) (hTm i) (hsub i) θ

theorem polynomial_projection_properties (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount G θ h) ≤ μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp only [he, curveIntersectionCount, Set.mem_empty_iff_false, false_and,
        Set.ofPred_false, Set.encard_empty, ENat.toENNReal_zero, lintegral_zero, measure_empty]
      exact ⟨measurable_const, fun _ => le_rfl⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_properties_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := by
    rw [← heq, projection_integral_union_countable G (S ∩ C) hD]
  constructor
  · simpa only [funext hproj] using hgood.1
  · intro θ
    rw [hproj]
    exact (hgood.2 θ).trans (measure_mono Set.sdiff_subset)

end EHP
end
end

-- ===== EHP.IntersectionBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem ae_polynomial_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_intersection_bound p hp hn] with θ hθ
  intro h
  obtain ⟨hfinite, hcard⟩ := hθ h
  rw [polynomial_intersection_count_eq, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard

theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)

theorem ae_polynomial_subset_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (S : Set ℂ)
    (hS : S ⊆ {z : ℂ | (p.eval z).im = 0}) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, curveIntersectionCount S θ h ≤ p.natDegree := by
  filter_upwards [ae_polynomial_intersection_bound p hp hn] with θ hθ
  exact fun h => (curveIntersectionCount_mono hS θ h).trans (hθ h)

end EHP
end
end

-- ===== EHP.ProjectionMeasurability =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem projection_count_ae_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    curveIntersectionCount (S ∪ D) θ =ᵐ[volume] curveIntersectionCount S θ := by
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩

theorem projection_count_measurable_of_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have heqf : curveIntersectionCount S θ =
      (fun h => ∑' i, curveIntersectionCount (T i) θ h) := by
    funext h
    rw [← heq, curveIntersectionCount_iUnion T hdis]
  rw [heqf]
  exact AEMeasurable.tsum (fun i => ((A i).crofton_subset (T i) (hTm i) (hsub i)).1 θ)

theorem polynomial_projection_count_aemeasurable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : AEMeasurable (curveIntersectionCount G θ) volume := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G θ = (fun _ : ℝ => (0 : ℝ≥0∞)) := by
        funext h
        simp [he, curveIntersectionCount]
      rw [hc]
      exact aemeasurable_const
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_count_measurable_of_analytic_cover G hG (fun i => A (v i)) ?_ θ
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hae := projection_count_ae_union_countable G (S ∩ C) hD θ
  rw [heq] at hae
  exact hgood.congr hae.symm

theorem curveIntersectionCount_union {S T : Set ℂ} (hdis : Disjoint S T) (θ h : ℝ) :
    curveIntersectionCount (S ∪ T) θ h =
      curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
  have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
      {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} :=
    hdis.mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, Set.encard_union_eq hd, ENat.toENNReal_add]

/-- Intersections confined to a countable set do not obstruct additivity
of the integrated projection counts. -/
theorem projection_integral_union (S T : Set ℂ) (hinter : (S ∩ T).Countable)
    (θ : ℝ) (hS : AEMeasurable (curveIntersectionCount S θ) volume)
    (_hT : AEMeasurable (curveIntersectionCount T θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ T) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∫⁻ h : ℝ, curveIntersectionCount T θ h := by
  have hnull : volume (normalProjection θ '' (S ∩ T)) = 0 :=
    (hinter.image _).measure_zero volume
  have hae : curveIntersectionCount (S ∪ T) θ =ᵐ[volume]
      fun h => curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
    have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
        {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      rw [Set.disjoint_left]
      intro z hz ht
      exact hh ⟨z, ⟨hz.1, ht.1⟩, hz.2⟩
    unfold curveIntersectionCount
    rw [heq, Set.encard_union_eq hd, ENat.toENNReal_add]
  rw [lintegral_congr_ae hae, lintegral_add_left' hS]

theorem curveIntersectionCount_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : Set.PairwiseDisjoint (I : Set ι) S) (θ h : ℝ) :
    curveIntersectionCount (⋃ i ∈ I, S i) θ h =
      ∑ i ∈ I, curveIntersectionCount (S i) θ h := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [curveIntersectionCount]
  | @insert i I hi ih =>
    have hd : Disjoint (S i) (⋃ j ∈ I, S j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdis (by simp) (by simp [hj]) (by intro he; exact hi (he ▸ hj))
    have hI : Set.PairwiseDisjoint (I : Set ι) S := by
      intro j hj k hk hjk
      exact hdis (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    simpa only [Finset.set_biUnion_insert, Finset.sum_insert hi,
      curveIntersectionCount_union hd] using congrArg
        (fun t => curveIntersectionCount (S i) θ h + t) (ih hI)

theorem projection_integral_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : Set.PairwiseDisjoint (I : Set ι) S)
    (θ : ℝ) (hm : ∀ i ∈ I, AEMeasurable (curveIntersectionCount (S i) θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (⋃ i ∈ I, S i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h := by
  simp_rw [curveIntersectionCount_biUnion_finset I S hdis]
  exact lintegral_finsetSum' I hm

end EHP
end
end

-- ===== EHP.ProjectedEnds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, Complex.sub_im]

/-- The projection error is controlled by the same derivative error in
every direction, including directions parallel to an asymptotic ray. -/
theorem projected_speed_error_bound (θ : ℝ) (u v : ℂ) (hu : ‖u‖ = 1) :
    abs (|normalProjection θ (u * v)| - |normalProjection θ u|) ≤ ‖v - 1‖ := by
  calc
    _ ≤ |normalProjection θ (u * v) - normalProjection θ u| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |normalProjection θ (u * v - u)| := by rw [normalProjection_sub]
    _ ≤ ‖u * v - u‖ := abs_normalProjection_le θ _
    _ = ‖v - 1‖ := by rw [← mul_sub_one, norm_mul, hu, one_mul]

theorem projection_count_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : u ≠ 0)
    (a b θ : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (han : ∀ z ∈ (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ,
      curveIntersectionCount ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) θ h) =
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  let g : ℂ → ℂ := fun z => f (u * z)
  have hgi : Set.InjOn g (Complex.ofReal '' Set.Icc a b) := by
    rintro z ⟨r, hr, rfl⟩ w ⟨s, hs, rfl⟩ heq
    exact mul_left_cancel₀ hu (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hga : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ g z := by
    rintro z ⟨r, hr, rfl⟩
    exact (han _ ⟨r, hr, rfl⟩).comp (analyticAt_const.mul analyticAt_id)
  have hgd (r : ℝ) (hr : r ∈ Set.Icc a b) :
      deriv g (r : ℂ) = u * deriv f (u * (r : ℂ)) := by
    have h := (han _ ⟨r, hr, rfl⟩).hasStrictDerivAt.comp (r : ℂ)
      ((hasStrictDerivAt_id (r : ℂ)).const_mul u)
    simpa only [g, Function.comp_def, mul_one, mul_comm] using h.hasDerivAt.deriv
  have heq := projection_count_integral g a b θ hgi hga
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => g t) '' Set.Icc a b) θ h) = _
  rw [heq]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro r hr
  dsimp only
  rw [hgd r hr]

theorem ray_derivative_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) atTop := by
  have hm : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).sub measurable_const).norm
  have hc : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  have ho : (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [hC] with r hr
    simpa [norm_pow, norm_inv, hu] using hr
  exact ho.integrableAtFilter hm.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- One starting radius works for all projection directions. -/
theorem projected_ray_error_integrable (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp
    (ray_derivative_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint := hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  refine ⟨hint, fun θ => ?_⟩
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|) := by
    unfold normalProjection
    apply Measurable.sub _ measurable_const
    apply continuous_abs.measurable.comp
    apply Complex.continuous_im.measurable.comp
    exact measurable_const.mul (measurable_const.mul
      ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable))
  apply hint.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun r => by
    simpa only [Real.norm_eq_abs] using projected_speed_error_bound θ u
      (deriv f (u * (r : ℂ))) hu)

end EHP
end
end

-- ===== EHP.ProjectionDecomposition =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

/-- The projection version of the core/end decomposition. Each end
contributes its absolute projected velocity, and shared endpoints have
zero measure in the offset variable. -/
theorem inverse_line_projection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p a) θ h) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b,
          ENNReal.ofReal |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    exact ((hanalytic _ (hbound u hu r hr)).continuousAt.comp
      (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc).continuousWithinAt
  have heq : inverseLineTruncation p b = inverseLineTruncation p a ∪ ⋃ u ∈ U, E u :=
    inverse_line_core_and_ends p hn f a b ha hab hinj hpower
  have hreal (u : ℂ) (hu : u ∈ U) : ∀ z ∈ E u, (p.eval z).im = 0 := by
    intro z hz
    have hzΓ : z ∈ inverseLineTruncation p b := by
      rw [heq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hz⟩⟩)
    exact ((mem_inverseLineTruncation p b z).mp hzΓ).1
  have hcount (u : ℂ) (hu : u ∈ U) : AEMeasurable (curveIntersectionCount (E u) θ) volume :=
    polynomial_projection_count_aemeasurable p hn (E u) (hcompact u hu).measurableSet
      (hreal u hu) θ
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hcountAll : AEMeasurable (curveIntersectionCount (⋃ u ∈ U, E u) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn _ hmeas ?_ θ
    intro z hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hzE⟩ := Set.mem_iUnion.mp hzu
    exact hreal u hu z hzE
  have hcore : AEMeasurable (curveIntersectionCount (inverseLineTruncation p a) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn
    · exact p.continuous.measurable
        ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
    · intro z hz
      exact ((mem_inverseLineTruncation p a z).mp hz).1
  have hinter : (inverseLineTruncation p a ∩ ⋃ u ∈ U, E u).Countable := by
    apply ((U.finite_toSet.image (fun u => f (u * (a : ℂ)))).countable).mono
    rintro z ⟨hz, hze⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
    obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
    have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
    exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [heq, projection_integral_union _ _ hinter θ hcore hcountAll,
    projection_integral_biUnion_finset U E hpair θ hcount]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply projection_count_ray_segment f u (by
    intro hz
    simpa [hz] using hunit u hu) a b θ
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)

end EHP
end
end

-- ===== EHP.ProjectedTail =====


section

noncomputable section

open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem continuous_normalProjection (θ : ℝ) : Continuous (normalProjection θ) := by
  unfold normalProjection
  fun_prop

theorem normalProjection_mul_real (θ : ℝ) (u : ℂ) (r : ℝ) :
    normalProjection θ (u * (r : ℂ)) = r * normalProjection θ u := by
  simp [normalProjection, Complex.mul_im, mul_comm]
  ring

theorem exterior_derivative_tendsto_one (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2)) :
    Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto (by simpa using hi.pow 2)
  simpa using hd.add (tendsto_const_nhds (x := (1 : ℂ)))

theorem projected_ray_position_error_tendsto_zero (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ : ℝ) :
    Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ))) -
      r * normalProjection θ u) atTop (𝓝 0) := by
  have hz : Tendsto (fun w : ℂ => f w - w) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto tendsto_inv₀_cobounded
  have h := (continuous_normalProjection θ).continuousAt.tendsto.comp
    (hz.comp (tendsto_unit_ray_cobounded u hu))
  change Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ)) - u * (r : ℂ)))
    atTop (𝓝 (normalProjection θ 0)) at h
  have hzero : normalProjection θ 0 = 0 := by simp [normalProjection]
  simpa only [normalProjection_sub, normalProjection_mul_real, hzero] using h

theorem hasStrictDerivAt_projected_ray (f : ℂ → ℂ) (u : ℂ) (θ r : ℝ)
    (hf : AnalyticAt ℂ f (u * (r : ℂ))) :
    HasStrictDerivAt (fun t : ℝ => normalProjection θ (f (u * (t : ℂ))))
      (normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
  have h := (hf.hasStrictDerivAt.comp (r : ℂ)
    ((hasStrictDerivAt_id (r : ℂ)).const_mul u)).const_mul
      (Complex.exp (-(θ : ℂ) * Complex.I))
  have hh := hasStrictDerivAt_im_comp_ofReal h
  simpa only [Function.comp_def, normalProjection, mul_one, mul_comm (deriv f _) u] using hh

/-- In any direction not parallel to the asymptotic ray, its oriented
projection is strictly increasing sufficiently far out. -/
theorem projected_ray_eventually_strictMono (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) ∧
      ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) := by
  have hd := (exterior_derivative_tendsto_one f hO).comp (tendsto_unit_ray_cobounded u hu)
  have hc : Continuous (fun v : ℂ => ε * normalProjection θ (u * v)) := by
    exact continuous_const.mul ((continuous_normalProjection θ).comp (continuous_const.mul continuous_id))
  have hpos : ∀ᶠ r : ℝ in atTop,
      0 < ε * normalProjection θ (u * deriv f (u * (r : ℂ))) := by
    have ht := hc.continuousAt.tendsto.comp hd
    apply ht.eventually
    simpa using lt_mem_nhds hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  let R := max 1 (max R₀ R₁)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁' : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hder (r : ℝ) (hr : r ∈ Set.Ici R) :
      HasStrictDerivAt (fun t : ℝ => ε * normalProjection θ (f (u * (t : ℂ))))
        (ε * normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
    apply (hasStrictDerivAt_projected_ray f u θ r ?_).const_mul ε
    apply han
    simpa [norm_mul, hu, abs_of_pos (hR.trans_le hr)] using hR₀.trans hr
  have hcont : ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ))))
      (Set.Ici R) := fun r hr => (hder r hr).hasDerivAt.continuousAt.continuousWithinAt
  refine ⟨R, hR, hR₀, ?_, hcont⟩
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici R) hcont
  · intro r hr
    exact (hder r (interior_subset hr)).hasDerivAt.hasDerivWithinAt
  · intro r hr
    exact hR₁ r (hR₁'.trans (interior_subset hr))

theorem projected_ray_tendsto_atTop (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    Tendsto (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) atTop atTop := by
  have herr := (projected_ray_position_error_tendsto_zero f hO u hu θ).const_mul ε
  have hlin : Tendsto (fun r : ℝ => (ε * normalProjection θ u) * r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id
  have h := hlin.atTop_add herr
  convert h using 1
  funext r
  ring

end EHP
end
end

-- ===== EHP.ProjectionReal =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

def projectionLength (S : Set ℂ) (θ : ℝ) : ℝ :=
  (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal

theorem projectionLength_nonneg (S : Set ℂ) (θ : ℝ) : 0 ≤ projectionLength S θ :=
  ENNReal.toReal_nonneg

theorem polynomial_projectionLength_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) (θ : ℝ) :
    projectionLength S θ ≤ (μH[1] S).toReal :=
  ENNReal.toReal_mono hfinite.ne ((polynomial_projection_properties p hn S hS hreal).2 θ)

theorem polynomial_projectionLength_integrable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) :
    IntegrableOn (projectionLength S) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_toReal_of_lintegral_ne_top
    (polynomial_projection_properties p hn S hS hreal).1.aemeasurable
  rw [crofton_polynomial_real_subset p hn S hS hreal]
  exact ENNReal.mul_ne_top (by norm_num) hfinite.ne

theorem integral_polynomial_projectionLength (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, projectionLength S θ) = 2 * (μH[1] S).toReal := by
  have hdata := polynomial_projection_properties p hn S hS hreal
  unfold projectionLength
  rw [integral_toReal hdata.1.aemeasurable
    (Filter.Eventually.of_forall (fun θ => (hdata.2 θ).trans_lt hfinite)),
    crofton_polynomial_real_subset p hn S hS hreal, ENNReal.toReal_mul]
  norm_num

theorem inverse_line_real_projection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    projectionLength (inverseLineTruncation p b) θ =
      projectionLength (inverseLineTruncation p a) θ +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  have heq := inverse_line_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower
  have hmeas : MeasurableSet (inverseLineTruncation p b) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hreal : ∀ z ∈ inverseLineTruncation p b, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1
  have hfinite : (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) < ⊤ :=
    ((polynomial_projection_properties p hn _ hmeas hreal).2 θ).trans_lt
      (inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree))
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  unfold projectionLength
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|) :=
    continuous_abs.measurable.comp ((continuous_normalProjection θ).measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp
        (continuous_const.mul Complex.continuous_ofReal).measurable)))
  have hi := integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Icc a b))
    (Filter.Eventually.of_forall (fun r : ℝ => abs_nonneg
      (normalProjection θ (u * deriv f (u * (r : ℂ)))))) hm.aestronglyMeasurable
  rw [← hi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end EHP
end
end

-- ===== EHP.ProjectionDeficitLimit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

def modelProjectionSlope (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), |normalProjection θ u|

theorem modelProjectionSlope_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ modelProjectionSlope n θ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem modelProjectionSlope_le (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    modelProjectionSlope n θ ≤ 2 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  calc
    _ ≤ ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact (abs_normalProjection_le θ u).trans_eq
        (Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne')
    _ = 2 * n := by simp [hcard]

theorem inverse_line_projection_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ =
      modelProjectionSlope p.natDegree θ * a - projectionLength (inverseLineTruncation p a) θ -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
            |normalProjection θ u|) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|)
        volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunit, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact (continuous_abs.continuousAt.comp
      ((continuous_normalProjection θ).continuousAt.comp (hd.const_mul u))).continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * |normalProjection θ u| := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum :
      (∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∑ u ∈ U, ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * modelProjectionSlope p.natDegree θ := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [inverse_line_real_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring

/-- Every direction has a finite renormalized projection limit. The
radius for the integral representation is independent of the direction. -/
theorem exists_centered_projection_deficit_limits (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, ∀ θ : ℝ, Tendsto
      (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
        projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ)) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U, ∀ θ : ℝ,
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact (hlim a ha).2
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  let D : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree θ * a -
    projectionLength (inverseLineTruncation p a) θ -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|)
  refine ⟨D, fun θ => ?_⟩
  have ht : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * a -
      projectionLength (inverseLineTruncation p a) θ -
      ∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) atTop (𝓝 (D θ)) := by
    apply tendsto_const_nhds.sub
    apply tendsto_finsetSum U
    intro u hu
    exact intervalIntegral_tendsto_integral_Ioi a
      ((ha.1 u hu θ).mono_set Set.Ioi_subset_Ici_self) tendsto_id
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_projection_renormalized_identity p hn f a b θ hap hab hinja hana hpowa).symm

end EHP
end
end

-- ===== EHP.InfiniteEnds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem inverse_real_eq_core_and_infinite_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ici a := by
  ext z
  constructor
  · intro hz
    let b := max a (1 + ‖p.eval z‖)
    have hab : a ≤ b := le_max_left _ _
    have hb : 1 ≤ b := (by linarith [norm_nonneg (p.eval z)] : 1 ≤ 1 + ‖p.eval z‖).trans
      (le_max_right _ _)
    have hzb : z ∈ inverseLineTruncation p b := by
      rw [mem_inverseLineTruncation]
      refine ⟨hz, ?_⟩
      exact (le_trans (by linarith : ‖p.eval z‖ ≤ 1 + ‖p.eval z‖)
        (le_max_right _ _)).trans (le_self_pow₀ hb hn.ne')
    rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower] at hzb
    rcases hzb with hcore | hends
    · exact Or.inl hcore
    · right
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, hr.1, rfl⟩⟩
  · rintro (hcore | hends)
    · exact ((mem_inverseLineTruncation p a z).mp hcore).1
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      have hzr : f (u * (r : ℂ)) ∈ inverseLineTruncation p r := by
        rw [inverse_line_core_and_ends p hn f a r ha hr hinj hpower]
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
          ⟨hu, r, ⟨hr, le_rfl⟩, rfl⟩⟩)
      exact ((mem_inverseLineTruncation p r _).mp hzr).1

theorem inverse_real_eq_core_and_open_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a := by
  rw [inverse_real_eq_core_and_infinite_ends p hn f a ha hinj hpower]
  apply Set.Subset.antisymm
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      rcases lt_or_eq_of_le (Set.mem_Ici.mp hr) with hlt | heq
      · exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, hlt, rfl⟩⟩)
      · subst r
        left
        rw [inverse_line_core_and_ends p hn f a a ha le_rfl hinj hpower]
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
          ⟨hu, a, ⟨le_rfl, le_rfl⟩, rfl⟩⟩)
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
        ⟨hu, r, Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le, rfl⟩⟩)

end EHP
end
end

-- ===== EHP.RootDirections =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_neg (θ : ℝ) (z : ℂ) :
    normalProjection θ (-z) = -normalProjection θ z := by
  simp [normalProjection]

theorem normalProjection_eq_norm_mul_sin (θ : ℝ) (v : ℂ) :
    normalProjection θ v = ‖v‖ * Real.sin (v.arg - θ) := by
  have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
      (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (-(θ : ℂ) * Complex.I) *
          ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
        congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
      _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
          Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  unfold normalProjection
  rw [hc]
  simp [Complex.mul_im, Complex.exp_im]

theorem countable_zero_projection_directions (u : ℂ) (hu : u ≠ 0) :
    {θ : ℝ | normalProjection θ u = 0}.Countable := by
  apply (Set.countable_range (fun k : ℤ => u.arg - (k : ℝ) * Real.pi)).mono
  intro θ hθ
  change normalProjection θ u = 0 at hθ
  rw [normalProjection_eq_norm_mul_sin] at hθ
  have hs : Real.sin (u.arg - θ) = 0 := (mul_eq_zero.mp hθ).resolve_left (norm_ne_zero_iff.mpr hu)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k, by linarith⟩

theorem ae_root_directions_nondegenerate (n : ℕ) (hn : 0 < n) :
    ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0 := by
  apply (eventually_all_finset _).mpr
  intro u hu
  have hn2 : 0 < 2 * n := by omega
  have hunit : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hunz : u ≠ 0 := by intro hz; simp [hz] at hunit
  rw [ae_iff]
  simpa using (countable_zero_projection_directions u hunz).measure_zero volume

theorem neg_mem_even_roots {n : ℕ} (hn : 0 < n) {u : ℂ}
    (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
    -u ∈ nthRootsFinset (2 * n) (1 : ℂ) := by
  have hn2 : 0 < 2 * n := by omega
  rw [mem_nthRootsFinset hn2 1] at hu ⊢
  simpa [pow_mul] using hu

/-- Exactly half of the asymptotic rays point to each side of any
nonparallel projection direction. -/
theorem positive_root_directions_card (n : ℕ) (hn : 0 < n) (θ : ℝ)
    (hθ : ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0) :
    ((nthRootsFinset (2 * n) (1 : ℂ)).filter (fun u => 0 < normalProjection θ u)).card = n := by
  classical
  let U := nthRootsFinset (2 * n) (1 : ℂ)
  have hcard : U.card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) (by omega)).card_nthRootsFinset
  have hbij : (U.filter (fun u => 0 < normalProjection θ u)).card =
      (U.filter (fun u => ¬0 < normalProjection θ u)).card := by
    apply Finset.card_bij (fun u _ => -u)
    · intro u hu
      obtain ⟨hu, hpos⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨neg_mem_even_roots hn hu, by
        rw [normalProjection_neg]
        linarith⟩
    · intro u hu v hv heq
      exact neg_injective heq
    · intro v hv
      obtain ⟨hv, hneg⟩ := Finset.mem_filter.mp hv
      refine ⟨-v, Finset.mem_filter.mpr ⟨neg_mem_even_roots hn hv, ?_⟩, neg_neg v⟩
      rw [normalProjection_neg]
      have hne := hθ v hv
      have hle := le_of_not_gt hneg
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith
      · exact (hne heq).elim
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun u => 0 < normalProjection θ u)
  rw [← hbij, hcard] at hsplit
  change (U.filter (fun u => 0 < normalProjection θ u)).card = n
  omega

theorem integral_modelProjectionSlope (n : ℕ) (hn : 0 < n) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, modelProjectionSlope n θ) = 4 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  have hi (u : ℂ) : IntegrableOn (fun θ : ℝ => |normalProjection θ u|)
      (Set.Icc (0 : ℝ) Real.pi) := by
    have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    exact hc.continuousOn.integrableOn_Icc
  unfold modelProjectionSlope
  rw [integral_finsetSum _ (fun u _ => hi u)]
  have heach (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, |normalProjection θ u|) = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h := integral_absolute_normal_projection u
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    simpa only [normalProjection, hunorm, mul_one] using h
  rw [Finset.sum_congr rfl heach]
  simp [hcard]
  ring

end EHP
end
end

-- ===== EHP.TailIntersections =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem projected_ray_eventually_halfline (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ ∀ a : ℝ, R ≤ a →
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε * normalProjection θ (f (u * (a : ℂ)))) := by
  obtain ⟨R, hR, hR₀, hmono, hcont⟩ :=
    projected_ray_eventually_strictMono f R₀ han hO' u hu θ ε hε
  refine ⟨R, hR, hR₀, fun a ha => ?_⟩
  have hsub : Set.Ici a ⊆ Set.Ici R := Set.Ici_subset_Ici.mpr ha
  have hma := hmono.mono hsub
  exact ⟨hma, (hcont.mono hsub).image_Ioi_of_strictMonoOn hma
    (projected_ray_tendsto_atTop f hO u hu θ ε hε)⟩

/-- An open monotone end meets a projected line once precisely when its
offset lies beyond the projected endpoint. -/
theorem monotone_end_intersection_count (g : ℝ → ℂ) (a θ ε : ℝ) (hε : ε ≠ 0)
    (hmono : StrictMonoOn (fun r => ε * normalProjection θ (g r)) (Set.Ici a))
    (himage : (fun r => ε * normalProjection θ (g r)) '' Set.Ioi a =
      Set.Ioi (ε * normalProjection θ (g a))) (h : ℝ) :
    curveIntersectionCount (g '' Set.Ioi a) θ h =
      if ε * normalProjection θ (g a) < ε * h then 1 else 0 := by
  classical
  by_cases hh : ε * normalProjection θ (g a) < ε * h
  · rw [if_pos hh]
    obtain ⟨r, hr, her⟩ : ∃ r ∈ Set.Ioi a, ε * normalProjection θ (g r) = ε * h := by
      have hi : ε * h ∈ Set.Ioi (ε * normalProjection θ (g a)) := hh
      rw [← himage] at hi
      exact hi
    have hpr : normalProjection θ (g r) = h := mul_left_cancel₀ hε her
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = {g r} := by
      ext z
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hps⟩
        have hrs : s = r := hmono.injOn (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le)
          (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le) (by rw [hps, hpr])
        simp [hrs]
      · intro hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨⟨r, hr, rfl⟩, hpr⟩
    unfold curveIntersectionCount
    rw [heq]
    simp
  · rw [if_neg hh]
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨r, hr, rfl⟩, hpr⟩
      apply hh
      have hi := hmono (show a ∈ Set.Ici a from Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le) hr
      simpa [hpr] using hi
    unfold curveIntersectionCount
    rw [heq]
    simp

theorem core_disjoint_open_end (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    Disjoint (inverseLineTruncation p a)
      ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨r, hr, rfl⟩
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos (ha.trans hr)] using hr.le
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos (ha.trans hr)] using hnorm
  exact (not_le_of_gt hr) (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow)

theorem image_open_rays_disjoint (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hd := image_ray_segments_disjoint f a (max r s) ha hinj u v hu hv huv
  exact Set.disjoint_left.mp hd
    ⟨r, ⟨hr.le, le_max_left _ _⟩, hzr⟩ ⟨s, ⟨hs.le, le_max_right _ _⟩, hzs⟩

theorem inverse_real_intersection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a θ : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (ε : ℂ → ℝ)
    (hε : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ), ε u ≠ 0)
    (hmono : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a))
    (himage : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ))))) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      curveIntersectionCount (inverseLineTruncation p a) θ h +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        if ε u * normalProjection θ (f (u * (a : ℂ))) < ε u * h then 1 else 0 := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcore : Disjoint (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    rw [Set.disjoint_iUnion_right]
    intro u
    rw [Set.disjoint_iUnion_right]
    intro hu
    exact core_disjoint_open_end p hn f a ha hpower u (hunit u hu)
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_open_rays_disjoint f a ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_real_eq_core_and_open_ends p hn f a ha hinj hpower,
    curveIntersectionCount_union hcore,
    curveIntersectionCount_biUnion_finset U E hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  exact monotone_end_intersection_count (fun r => f (u * (r : ℂ))) a θ (ε u)
    (hε u hu) (hmono u hu) (himage u hu) h

end EHP
end
end

-- ===== EHP.HalflineIntegrals =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def halflineCount (ε c h : ℝ) : ℝ≥0∞ := if ε * c < ε * h then 1 else 0

theorem halflineCount_measurable (ε c : ℝ) : Measurable (halflineCount ε c) := by
  exact measurable_const.ite
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) measurable_const

theorem lintegral_halflineCount (ε c H : ℝ) (hε : ε = 1 ∨ ε = -1) (hc : |c| ≤ H) :
    (∫⁻ h in Set.Icc (-H) H, halflineCount ε c h) = ENNReal.ofReal (H - ε * c) := by
  have hc' := abs_le.mp hc
  rcases hε with rfl | rfl
  · have hf : halflineCount 1 c = (Set.Ioi c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, Set.indicator]
    have hset : Set.Ioi c ∩ Set.Icc (-H) H = Set.Ioc c H := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · exact fun hh => ⟨hh.1, hh.2.2⟩
      · exact fun hh => ⟨hh.1, hc'.1.trans hh.1.le, hh.2⟩
    rw [hf, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioi, hset, Real.volume_Ioc]
    simp
  · have hf : halflineCount (-1) c = (Set.Iio c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, Set.indicator]
    have hset : Set.Iio c ∩ Set.Icc (-H) H = Set.Ico (-H) c := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · exact fun hh => ⟨hh.2.1, hh.1⟩
      · exact fun hh => ⟨hh.2, hh.1, hh.2.le.trans hc'.2⟩
    rw [hf, lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico]
    congr 1
    ring

theorem projection_count_support_bound (S : Set ℂ) (θ H : ℝ)
    (hS : ∀ z ∈ S, |normalProjection θ z| ≤ H) :
    Function.support (curveIntersectionCount S θ) ⊆ Set.Icc (-H) H := by
  intro h hh
  by_contra hn
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, he⟩
    exact hn (abs_le.mp (he ▸ hS z hz))
  apply hh
  simp [curveIntersectionCount, heq]

/-- A global intersection bound controls the core by the signed
positions of its outward monotone ends. -/
theorem projectionLength_le_signed_endpoints {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    projectionLength S θ ≤ ∑ i ∈ I, ε i * c i := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let H := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hH : 0 ≤ H := (hB.le.trans (by dsimp [H]; linarith))
  have hcs (i : ι) (hi : i ∈ I) : |c i| ≤ H := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi
    dsimp [H]
    linarith
  have hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H := by
    intro z hz
    exact (abs_normalProjection_le θ z).trans ((hBS z hz).trans (by dsimp [H]; linarith))
  have hle : (∫⁻ h in Set.Icc (-H) H, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h) ≤
      ∫⁻ _ in Set.Icc (-H) H, (n : ℝ≥0∞) :=
    lintegral_mono hcount
  rw [lintegral_add_left' hm.restrict,
    lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
    setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj),
    setLIntegral_const, Real.volume_Icc] at hle
  have heach (i : ι) (hi : i ∈ I) := lintegral_halflineCount (ε i) (c i) H (hε i hi) (hcs i hi)
  rw [Finset.sum_congr rfl heach] at hle
  have hright : (n : ℝ≥0∞) * ENNReal.ofReal (H - -H) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hleft := hle.trans_lt hright
  have hr := ENNReal.toReal_mono hright.ne hle
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mp hleft).1.ne
    (ENNReal.add_lt_top.mp hleft).2.ne,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at hr
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hc := abs_le.mp (hcs i hi) <;> linarith
  have hsreal : (∑ i ∈ I, (ENNReal.ofReal (H - ε i * c i)).toReal) =
      ∑ i ∈ I, (H - ε i * c i) :=
    Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hnonneg i hi))
  rw [hsreal] at hr
  rw [Finset.sum_sub_distrib] at hr
  have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
  rw [hcst] at hr
  change (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal ≤ _
  nlinarith

end EHP
end
end

-- ===== EHP.MissingIntersections =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem missing_intersections_on_window {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (θ H : ℝ) (hH : 0 ≤ H)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hc : ∀ i ∈ I, |c i| ≤ H)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h in Set.Icc (-H) H, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      ENNReal.ofReal ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  let N : ℝ → ℝ≥0∞ := fun h => curveIntersectionCount S θ h +
    ∑ i ∈ I, halflineCount (ε i) (c i) h
  let μ := volume.restrict (Set.Icc (-H) H)
  have hNm : AEMeasurable N μ := hm.restrict.add
    ((Finset.measurable_sum I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  have htop : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ) < ⊤ := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)) < ⊤
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hle : (∫⁻ h, N h ∂μ) ≤ ∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ := lintegral_mono hcount
  have hNfinite := hle.trans_lt htop
  have heq : (∫⁻ h, N h ∂μ) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∑ i ∈ I, ENNReal.ofReal (H - ε i * c i) := by
    dsimp only [N, μ]
    rw [lintegral_add_left' hm.restrict,
      lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
      setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj)]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => lintegral_halflineCount (ε i) (c i) H (hε i hi) (hc i hi))
  have hcoretop : (∫⁻ h : ℝ, curveIntersectionCount S θ h) < ⊤ := by
    rw [heq] at hNfinite
    exact (ENNReal.add_lt_top.mp hNfinite).1
  have hsumtop : (∑ i ∈ I, ENNReal.ofReal (H - ε i * c i)) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hh := abs_le.mp (hc i hi) <;> linarith
  have hrealN : (∫⁻ h, N h ∂μ).toReal = projectionLength S θ +
      (2 * n : ℝ) * H - ∑ i ∈ I, ε i * c i := by
    rw [heq, ENNReal.toReal_add hcoretop.ne hsumtop.ne,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    have hsreal : (∑ i ∈ I, (ENNReal.ofReal (H - ε i * c i)).toReal) =
        ∑ i ∈ I, (H - ε i * c i) :=
      Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hnonneg i hi))
    rw [hsreal, Finset.sum_sub_distrib]
    have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
    rw [hcst]
    unfold projectionLength
    ring
  have hconst : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ).toReal = (2 * n : ℝ) * H := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)).toReal = _
    rw [setLIntegral_const, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  change (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) = _
  have hfinite : (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) < ⊤ :=
    (lintegral_mono (fun _ => tsub_le_self)).trans_lt htop
  rw [← ENNReal.ofReal_toReal hfinite.ne]
  congr 1
  rw [lintegral_sub' hNm hNfinite.ne (Filter.Eventually.of_forall hcount),
    ENNReal.toReal_sub_of_le hle htop.ne, hrealN, hconst]
  unfold projectionLength
  ring

/-- Exhausting the offset axis removes the artificial window. The
missing-intersection integral is finite and equals the endpoint deficit. -/
theorem missing_intersections_integral {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h : ℝ, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      ENNReal.ofReal ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let K := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := hB.trans_le hKB
  have hcK (i : ι) (hi : i ∈ I) : |c i| ≤ K := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi
    dsimp [K]
    linarith
  have hN : AEMeasurable (fun h : ℝ => (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) volume :=
    aemeasurable_const.sub (hm.add
      (Finset.measurable_sum I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  apply (aecover_Icc (μ := volume) tendsto_neg_atTop_atBot tendsto_id).lintegral_eq_of_tendsto _ hN
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with H hH
  exact (missing_intersections_on_window I n hcard S θ H (hK.le.trans hH) hm
    (fun z hz => (abs_normalProjection_le θ z).trans ((hBS z hz).trans (hKB.trans hH)))
    ε c hε (fun i hi => (hcK i hi).trans hH) hcount).symm

end EHP
end
end

-- ===== EHP.ProjectionDomination =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem modelProjectionSlope_integrable (n : ℕ) :
    IntegrableOn (modelProjectionSlope n) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_finsetSum
  intro u hu
  have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
    unfold normalProjection
    fun_prop
  exact hc.continuousOn.integrableOn_Icc

theorem integral_renormalized_projection (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi,
      (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) =
      2 * (2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal) := by
  have hm : MeasurableSet (inverseLineTruncation p R) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p R, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p R z).mp hz).1
  have hf : μH[1] (inverseLineTruncation p R) < ⊤ :=
    inverse_line_segment_length_lt_top p hn _ _
  rw [integral_sub ((modelProjectionSlope_integrable p.natDegree).mul_const R)
    (polynomial_projectionLength_integrable p hn _ hm hr hf),
    integral_mul_const, integral_modelProjectionSlope p.natDegree hn,
    integral_polynomial_projectionLength p hn _ hm hr hf]
  ring

theorem interval_integral_bound_by_tail {e g : ℝ → ℝ} (a b : ℝ) (hab : a ≤ b)
    (he : IntegrableOn e (Set.Ici a)) (hg : IntegrableOn g (Set.Ici a))
    (hbound : ∀ r ∈ Set.Ici a, |e r| ≤ g r) :
    |∫ r in a..b, e r| ≤ ∫ r in Set.Ici a, g r := by
  have hsub : Set.Ioc a b ⊆ Set.Ici a := fun r hr => hr.1.le
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ r in Set.Ioc a b, ‖e r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioc a b)) e
    _ ≤ ∫ r in Set.Ioc a b, g r :=
      integral_mono_ae (he.mono_set hsub).norm (hg.mono_set hsub)
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => by
          simpa only [Real.norm_eq_abs] using hbound r (hsub hr)))
    _ ≤ ∫ r in Set.Ici a, g r :=
      setIntegral_mono_set hg
        (ae_restrict_of_forall_mem measurableSet_Ici (fun r hr =>
          (abs_nonneg _).trans (hbound r hr))) (Filter.Eventually.of_forall hsub)

theorem renormalized_projection_uniform_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (han : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (hg : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a))
    (he : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a)) :
    |modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ| ≤
      2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hterm (u : ℂ) (hu : u ∈ U) :
      |∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)| ≤ ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
    apply interval_integral_bound_by_tail a b hab (he u hu) (hg u hu)
    intro r hr
    apply projected_speed_error_bound
    exact Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hm : MeasurableSet (inverseLineTruncation p a) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p a, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p a z).mp hz).1
  have hcore := polynomial_projectionLength_bound p hn _ hm hr
    (inverse_line_segment_length_lt_top p hn _ _) θ
  have hlead : |modelProjectionSlope p.natDegree θ * a| ≤ 2 * p.natDegree * a := by
    rw [abs_of_nonneg (mul_nonneg (modelProjectionSlope_nonneg _ _) ha.le)]
    exact mul_le_mul_of_nonneg_right (modelProjectionSlope_le _ hn θ) ha.le
  rw [inverse_line_projection_renormalized_identity p hn f a b θ ha hab hinj han hpower]
  calc
    _ ≤ |modelProjectionSlope p.natDegree θ * a| +
        |projectionLength (inverseLineTruncation p a) θ| +
        |∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
        ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
      apply add_le_add
      · rw [abs_of_nonneg (projectionLength_nonneg _ _)]
        exact add_le_add hlead hcore
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)

end EHP
end
end

-- ===== EHP.AngularDeficitLimit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem renormalized_projection_integrable (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    IntegrableOn (fun θ : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) (Set.Icc (0 : ℝ) Real.pi) := by
  apply ((modelProjectionSlope_integrable p.natDegree).mul_const R).sub
  apply polynomial_projectionLength_integrable p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1
  · exact inverse_line_segment_length_lt_top p hn _ _

theorem exists_centered_projection_uniform_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ,
      |modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ| ≤ C := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlim a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  refine ⟨2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
    ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖, ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  intro θ
  exact renormalized_projection_uniform_bound p hn f a b θ hap hab hinja hana hpowa
    (fun u hu => (ha.1 u hu).1) (fun u hu => (ha.1 u hu).2 θ)

/-- Angular dominated convergence is proved with a genuine uniform
majorant. In particular the limit is integrable, rather than only a
pointwise or formal subtraction of two infinite integrals. -/
theorem centered_deficit_is_angular_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, IntegrableOn D (Set.Icc (0 : ℝ) Real.pi) ∧
      (∀ θ : ℝ, Tendsto
        (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
          projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) ∧
      Tendsto (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (inverseLineTruncation p R)).toReal) atTop
        (𝓝 ((∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2)) := by
  obtain ⟨D, hD⟩ := exists_centered_projection_deficit_limits p hp hn hcenter
  obtain ⟨C, hC⟩ := exists_centered_projection_uniform_bound p hp hn hcenter
  let μ := volume.restrict (Set.Icc (0 : ℝ) Real.pi)
  let G : ℝ → ℝ → ℝ := fun R θ => modelProjectionSlope p.natDegree θ * R -
    projectionLength (inverseLineTruncation p R) θ
  have hG (R : ℝ) : AEStronglyMeasurable (G R) μ :=
    (renormalized_projection_integrable p hn R).aestronglyMeasurable
  have hDae : ∀ᵐ θ ∂μ, Tendsto (fun R : ℝ => G R θ) atTop (𝓝 (D θ)) :=
    Filter.Eventually.of_forall hD
  have hDm : AEStronglyMeasurable D μ := aestronglyMeasurable_of_tendsto_ae atTop hG hDae
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ θ ∂μ, ‖G R θ‖ ≤ C := by
    filter_upwards [hC] with R hR
    exact Filter.Eventually.of_forall (fun θ => by simpa only [Real.norm_eq_abs] using hR θ)
  have hCD (θ : ℝ) : ‖D θ‖ ≤ C := by
    apply le_of_tendsto (hD θ).norm
    filter_upwards [hC] with R hR
    simpa only [Real.norm_eq_abs] using hR θ
  have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  have hDi : Integrable D μ := hconst.mono' hDm (Filter.Eventually.of_forall hCD)
  have hlim : Tendsto (fun R : ℝ => ∫ θ, G R θ ∂μ) atTop (𝓝 (∫ θ, D θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall hG) hbound hconst hDae
  refine ⟨D, hDi, hD, ?_⟩
  have hl := hlim.div_const 2
  apply hl.congr'
  apply Filter.Eventually.of_forall
  intro R
  change (∫ θ in Set.Icc (0 : ℝ) Real.pi,
    (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) / 2 = _
  rw [integral_renormalized_projection p hn R]
  ring

end EHP
end
end

-- ===== EHP.DeficitNonnegative =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem centered_projection_deficit_spec_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ ∧ ENNReal.ofReal (D θ) =
      ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  filter_upwards [ae_polynomial_intersection_bound p hp hn,
    ae_root_directions_nondegenerate p.natDegree hn] with θ hcount hθ
  let ε : ℂ → ℝ := fun u => if 0 < normalProjection θ u then 1 else -1
  have heps (u : ℂ) : ε u = 1 ∨ ε u = -1 := by
    dsimp [ε]
    split_ifs <;> simp
  have hsign (u : ℂ) : ε u * normalProjection θ u = |normalProjection θ u| := by
    dsimp [ε]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · simp [abs_of_nonpos (le_of_not_gt hpos)]
  have hepspos (u : ℂ) (hu : u ∈ U) : 0 < ε u * normalProjection θ u := by
    rw [hsign]
    exact abs_pos.mpr (hθ u hu)
  have hepsne (u : ℂ) (hu : u ∈ U) : ε u ≠ 0 := by
    intro hz
    have hh := hepspos u hu
    simp [hz] at hh
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ)))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    obtain ⟨R, hR, hRbase, hh⟩ := projected_ray_eventually_halfline f R₀
      (fun w hw => (hall w hw).1) hO hO' u (hunit u hu) θ (ε u) (hepspos u hu)
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hh a ha
  have hbound : ∀ᶠ b : ℝ in atTop,
      (projectionLength (inverseLineTruncation p b) θ ≤
        ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) ∧
      (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) =
      ENNReal.ofReal ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) := by
    filter_upwards [hevent, eventually_ge_atTop R₀] with b hb hbR
    have hbp : 0 < b := hR₀.trans_le hbR
    have hinjb : Set.InjOn f {w | b ≤ ‖w‖} := hinj.mono (fun w hw => hbR.trans hw)
    have hpowerb : ∀ w, b ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
      fun w hw => (hall w (hbR.trans hw)).2
    have hcompact : IsCompact (inverseLineTruncation p b) :=
      (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
        (isCompact_Icc.image Complex.continuous_ofReal)
    have hmeas := polynomial_projection_count_aemeasurable p hn _ hcompact.measurableSet
      (fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1) θ
    have heq (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h =
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h :=
      (inverse_real_intersection_decomposition p hn f b θ hbp hinjb hpowerb ε
        hepsne (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) h).symm
    have hcount' (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h ≤ p.natDegree := by
      rw [heq]
      exact hcount h
    refine ⟨projectionLength_le_signed_endpoints U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount', ?_⟩
    have hh := missing_intersections_integral U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount'
    simpa only [heq] using hh
  have herror : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * b -
      ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) atTop (𝓝 0) := by
    have hterm (u : ℂ) (hu : u ∈ U) : Tendsto
        (fun b : ℝ => ε u * (b * normalProjection θ u - normalProjection θ (f (u * (b : ℂ)))))
        atTop (𝓝 0) := by
      have ht := (projected_ray_position_error_tendsto_zero f hO u (hunit u hu) θ).neg.const_mul (ε u)
      simpa only [neg_sub, neg_zero, mul_zero] using ht
    have ht := tendsto_finsetSum U hterm
    simp only [Finset.sum_const_zero] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro b
    dsimp only [modelProjectionSlope]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← hsign u]
    ring
  have hnonneg : 0 ≤ D θ := by
    apply le_of_tendsto_of_tendsto herror (hD θ)
    filter_upwards [hbound] with b hb
    exact sub_le_sub_left hb.1 _
  refine ⟨hnonneg, ?_⟩
  have hrealend : Tendsto (fun b : ℝ =>
      (∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) atTop (𝓝 (D θ)) := by
    have ht := (hD θ).sub herror
    rw [sub_zero] at ht
    apply ht.congr'
    exact Filter.Eventually.of_forall (fun _ => by ring)
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrealend
  have hconst : Tendsto (fun b : ℝ => ENNReal.ofReal
      ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ)) atTop
      (𝓝 (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hbound] with b hb
    exact hb.2
  exact tendsto_nhds_unique hof hconst

theorem centered_projection_deficit_nonneg_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ :=
  (centered_projection_deficit_spec_ae p hp hn hcenter D hD).mono (fun _ h => h.1)

/-- Nonnegativity of the actual target-truncated line deficit for every
centered monic polynomial, with no assumption that its coefficients or
critical values are real. -/
theorem exists_centered_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  refine ⟨(∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2, ?_, hlim⟩
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae (centered_projection_deficit_nonneg_ae p hp hn hcenter D hD)

theorem exists_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨d, hd, hlim⟩ := exists_centered_nonnegative_line_deficit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨d, hd, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hlim

end EHP
end
end

-- ===== EHP.AffineDeficit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))

/-- The simultaneous source/target rotation used to normalize a line
preserves both monicity and the geometric length of each truncation. -/
theorem normalize_affine_line (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      ∀ R : ℝ, μH[1] (inverseLineTruncation q R) = μH[1] (affineLineTruncation p w₀ u R) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  refine ⟨q, hmon, hdeg, ?_⟩
  intro R
  have heq : inverseLineTruncation q R =
      (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
    ext z
    change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
    rw [hdeg]
    change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
      ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
    have hqeval : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      ring
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [hqeval, ← he]
      simp [inv_mul_cancel₀ hu0, ← mul_assoc]
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  have hs : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

/-- The finite target-truncation limit exists for every affine line,
with no reality or centering assumption on the monic polynomial. -/
theorem exists_affine_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 D) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨D, hD⟩ := exists_line_deficit_limit q hq (by simpa [hdeg] using hn)
  exact ⟨D, by simpa only [hdeg, heq] using hD⟩

end EHP
end
end

-- ===== EHP.AffineNonnegative =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem exists_nonnegative_affine_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 d) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit q hq (by simpa [hdeg] using hn)
  exact ⟨d, hd, by simpa only [hdeg, heq] using hlim⟩

end EHP
end
end

-- ===== EHP.DeficitCrofton =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

/-- The finite real limit of the actual target-truncated length deficit.
Existence is proved below for every monic polynomial of positive degree. -/
def lineDeficit (p : ℂ[X]) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (inverseLineTruncation p R)).toReal)

theorem tendsto_lineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (inverseLineTruncation p R)).toReal) atTop (𝓝 (lineDeficit p)) :=
  tendsto_nhds_limUnder (exists_line_deficit_limit p hp hn)

theorem lineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    0 ≤ lineDeficit p := by
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit p hp hn
  rwa [tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim]

/-- Crofton's deficit formula with the target cutoff used in the manuscript.
The finite limit, angular dominated convergence and missing-intersection
identity are all proved; this is not an assumption about renormalized lengths. -/
theorem centered_lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ENNReal.ofReal (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  have hspec := centered_projection_deficit_spec_ae p hp hn hcenter D hD
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) Real.pi)] D :=
    ae_restrict_of_ae (hspec.mono (fun _ h => h.1))
  have hid : lineDeficit p = (∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2 :=
    tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim
  rw [hid, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [ofReal_integral_eq_lintegral_ofReal hDi hnonneg]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (hspec.mono (fun _ h => h.2))

theorem lineDeficit_comp_translate (p : ℂ[X]) (c : ℂ) :
    lineDeficit (p.comp (X + C c)) = lineDeficit p := by
  simp only [lineDeficit, natDegree_comp_translate, inverse_line_length_comp_translate]

end EHP
end
end

-- ===== EHP.ProjectiveArgument =====


section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

/-- An argument modulo pi, in the chart excluding the imaginary axis. -/
def projectiveArgument (z : ℂ) : ℝ := Real.arctan (z.im / z.re)

theorem projectiveArgument_mem (z : ℂ) :
    projectiveArgument z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

theorem projectiveArgument_fiber (z : ℂ) (hz : z ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (z.re ≠ 0 ∧ projectiveArgument z = φ) ↔
      (Complex.exp (-(φ : ℂ) * Complex.I) * z).im = 0 := by
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have he : (Complex.exp (-(φ : ℂ) * Complex.I) * z).im =
      Real.cos φ * z.im - Real.sin φ * z.re := by
    simp [Complex.mul_im, Complex.exp_re, Complex.exp_im]
    ring
  rw [he]
  constructor
  · rintro ⟨hr, ha⟩
    have ht : z.im / z.re = Real.tan φ := by
      rw [← ha, projectiveArgument, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos] at ht
    exact sub_eq_zero.mpr (by
      have := (div_eq_div_iff hr hc).mp ht
      nlinarith)
  · intro heq
    have hr : z.re ≠ 0 := by
      intro hr
      have hi : z.im = 0 := by
        have : Real.cos φ * z.im = 0 := by simpa [hr] using heq
        exact (mul_eq_zero.mp this).resolve_left hc
      exact hz (Complex.ext hr hi)
    refine ⟨hr, Real.arctan_eq_of_tan_eq ?_ hφ⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hr]
    nlinarith

theorem projectiveArgument_hasStrictDerivAt {f : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d x) (hx : (f x).re ≠ 0) :
    HasStrictDerivAt (fun t => projectiveArgument (f t)) (d / f x).im x := by
  have hr : HasStrictDerivAt (fun t => (f t).re) d.re x := by
    simpa using! (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have hi : HasStrictDerivAt (fun t => (f t).im) d.im x := by
    simpa using! (Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have h := (Real.hasStrictDerivAt_arctan ((f x).im / (f x).re)).comp x (hi.div hr hx)
  convert h using 1 <;> try rfl
  rw [Complex.div_im, Complex.normSq_apply]
  have hsq : (f x).re * (f x).re + (f x).im * (f x).im ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (f x).im]
  field_simp

/-- Distinct parameters where a complex curve meets a target line through zero. -/
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

theorem targetAngleCount_eq_projective_fiber (f : ℝ → ℂ)
    (hnz : ∀ x, f x ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    targetAngleCount f φ =
      realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
  apply congrArg (fun S : Set ℝ => (S.encard : ℝ≥0∞))
  ext x
  exact (projectiveArgument_fiber (f x) (hnz x) φ hφ).symm

/-- The angular multiplicity formula in one chart. Its right-hand side
is the absolute logarithmic derivative, with no choice of a continuous
global argument and no restriction on its stationary points. -/
theorem targetAngleCount_integral_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x in {x | (f x).re ≠ 0}, ENNReal.ofReal |(d x / f x).im| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (Complex.continuous_re.comp hfc) continuous_const).measurableSet.compl
  have hdm : Measurable (fun x => (d x / f x).im) :=
    Complex.continuous_im.measurable.comp (hd.div hfc.measurable)
  have hder (x : ℝ) (hx : x ∈ {x | (f x).re ≠ 0}) :
      HasStrictDerivAt (fun t => projectiveArgument (f t)) (d x / f x).im x :=
    projectiveArgument_hasStrictDerivAt (hf x) hx
  have hsupp : Function.support
      (realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0}) ⊆
        Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro φ hφ
    by_contra hout
    apply hφ
    have he : {x : ℝ | (f x).re ≠ 0 ∧ projectiveArgument (f x) = φ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hout (hx.2 ▸ projectiveArgument_mem (f x))
    simp only [realFiberCount, Set.mem_ofPred_eq, he, Set.encard_empty, ENat.toENNReal_zero]
  calc
    _ = ∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      exact targetAngleCount_eq_projective_fiber f hnz
    _ = ∫⁻ φ, realFiberCount (fun x => projectiveArgument (f x))
        {x | (f x).re ≠ 0} φ := setLIntegral_eq_of_support_subset hsupp
    _ = _ := real_area_formula _ _ _ hS hdm hder

theorem targetAngleCount_integral (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) (hcut : volume {x | (f x).re = 0} = 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x : ℝ, ENNReal.ofReal |(d x / f x).im| := by
  have hae : ∀ᵐ x : ℝ, x ∈ {x | (f x).re ≠ 0} := by
    rw [ae_iff]
    simpa using hcut
  rw [targetAngleCount_integral_chart f d hf hd hnz,
    Measure.restrict_eq_self_of_ae_mem hae]

theorem targetAngleCount_aemeasurable_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    AEMeasurable (targetAngleCount f)
      (volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (Complex.continuous_re.comp hfc) continuous_const).measurableSet.compl
  have hm := realFiberCount_aemeasurable
    (fun x => projectiveArgument (f x)) (fun x => (d x / f x).im)
    {x | (f x).re ≠ 0} hS (Complex.continuous_im.measurable.comp (hd.div hfc.measurable))
    (fun x hx => projectiveArgument_hasStrictDerivAt (hf x) hx)
  apply hm.restrict.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact (targetAngleCount_eq_projective_fiber f hnz φ hφ).symm

end EHP
end
end

-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr < 0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr < 0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end

-- ===== EHP.DeficitLowerBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem ae_realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  intro h
  apply realSlice_ne_zero p hp (Complex.exp_ne_zero _) h
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  rwa [he]

/-- Any measurable-region certificate for missing intersections gives a
lower bound for the actual limiting length deficit. The inequality is
stated for nonnegative functions so disjoint certified cells can be added. -/
theorem lineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤ ENNReal.ofReal (lineDeficit p) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (2 * lineDeficit p) := by
    rw [centered_lineDeficit_crofton p hp hn hcenter]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono (hθ)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel

theorem two_le_missing_of_count_bound (n : ℕ) (hn : 2 ≤ n) (N : ℝ≥0∞)
    (hN : N ≤ (n - 2 : ℕ)) : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) - N := by
  apply ENNReal.le_sub_of_add_le_left (ne_of_lt (hN.trans_lt (ENNReal.natCast_lt_top _)))
  calc
    N + 2 ≤ ((n - 2 : ℕ) : ℝ≥0∞) + 2 := add_le_add hN le_rfl
    _ = (n : ℝ≥0∞) := by exact_mod_cast Nat.sub_add_cancel hn

/-- The area of the negative-discriminant slices is a rigorous lower
bound, including all parameter collisions allowed by the polynomial. -/
theorem lineDeficit_ge_cubic_discriminant_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hcenter : IsCentered p) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0
        then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (lineDeficit p) := by
  classical
  apply lineDeficit_ge_intersection_bound p hp (by omega) hcenter
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with hd
  · simp only [mul_one]
    exact two_le_missing_of_count_bound p.natDegree (by omega) _
      (sliceCubic_discr_neg_intersection_bound p θ h hn (hθ h) hd)
  · simp

end EHP
end
end

-- ===== EHP.GeneralSlices =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc

theorem countable_sine_zero_directions (n : ℕ) (hn : 0 < n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith

theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm

theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (Complex.exp ((θ : ℂ) * Complex.I)) h

end EHP
end
end

-- ===== EHP.PolynomialAngleVariation =====


section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem polynomial_real_parameter_hasStrictDerivAt (P : ℂ[X]) (x : ℝ) :
    HasStrictDerivAt (fun t : ℝ => P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
  have h := ((P.hasStrictDerivAt (x : ℂ)).hasStrictFDerivAt.restrictScalars ℝ).comp
    x Complex.ofRealCLM.hasStrictFDerivAt
  simpa using! h.hasStrictDerivAt

/-- The only chart cut consists of zeros of a nonzero real polynomial. -/
theorem polynomial_real_part_zero_null (P : ℂ[X])
    (hP : imaginaryPart (C Complex.I * P) ≠ 0) :
    volume {x : ℝ | (P.eval (x : ℂ)).re = 0} = 0 := by
  have he : {x : ℝ | (P.eval (x : ℂ)).re = 0} =
      {x : ℝ | (imaginaryPart (C Complex.I * P)).IsRoot x} := by
    ext x
    simp [Polynomial.IsRoot, imaginaryPart_eval, Complex.mul_im]
  rw [he]
  exact (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume

theorem polynomial_real_angle_integral (P : ℂ[X])
    (hnz : ∀ x : ℝ, P.eval (x : ℂ) ≠ 0)
    (hP : imaginaryPart (C Complex.I * P) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (x : ℂ)) φ) =
        ∫⁻ x : ℝ, ENNReal.ofReal |(P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im| :=
  targetAngleCount_integral _ _ (polynomial_real_parameter_hasStrictDerivAt P)
    (P.derivative.continuous.comp Complex.continuous_ofReal).measurable hnz
    (polynomial_real_part_zero_null P hP)

/-- The polynomial obtained by restricting a complex polynomial to a source line. -/
def sourceLinePolynomial (P : ℂ[X]) (u : ℂ) (h : ℝ) : ℂ[X] :=
  P.comp (C u * X + C (u * (h : ℂ) * Complex.I))

theorem sourceLinePolynomial_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).eval (x : ℂ) =
      P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  simp only [sourceLinePolynomial, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  ring

theorem sourceLinePolynomial_derivative_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).derivative.eval (x : ℂ) =
      u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  simp only [sourceLinePolynomial, derivative_comp, derivative_add,
    derivative_C_mul_X, derivative_C, add_zero, eval_mul, eval_C, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]
  congr 1
  congr 1
  ring

theorem sourceLinePolynomial_chart_ne_zero (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0) :
    imaginaryPart (C Complex.I * sourceLinePolynomial P u h) ≠ 0 := by
  have he : (sourceLinePolynomial P u h).coeff P.natDegree =
      P.leadingCoeff * u ^ P.natDegree := by
    have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
    have hh := P.coeff_comp_degree_mul_degree
      (q := C u * X + C (u * (h : ℂ) * Complex.I)) (by rw [hl]; decide)
    simpa only [sourceLinePolynomial, hl, mul_one, leadingCoeff_linear hu] using hh
  intro hz
  have hh := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) hz
  simp only [imaginaryPart_coeff, coeff_C_mul, he, coeff_zero, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hh
  exact hreal hh

theorem polynomial_sourceLine_angle_integral (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0)
    (hnz : ∀ x : ℝ, P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))) φ) =
        ∫⁻ x : ℝ, ENNReal.ofReal
          |(u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) /
            P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im| := by
  have hh := polynomial_real_angle_integral (sourceLinePolynomial P u h)
    (by simpa only [sourceLinePolynomial_eval] using hnz)
    (sourceLinePolynomial_chart_ne_zero P u h hu hreal)
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using hh

theorem ae_source_lines_miss_roots (P : ℂ[X]) (hP : P ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0 := by
  let Z : Set ℂ := {z | P.IsRoot z}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hae : ∀ᵐ h : ℝ, h ∉ normalProjection θ '' Z := by
    rw [ae_iff]
    convert (hZ.image (normalProjection θ)).measure_zero volume using 1
    congr 1
    ext a
    simp
  filter_upwards [hae] with h hh
  intro x hx
  exact hh ⟨_, hx, normalProjection_rotated_line θ h x⟩

/-- The argument-variation identity holds for almost every source line,
without symmetry or simplicity assumptions on the polynomial. -/
theorem ae_polynomial_sourceLine_angle_integral (P : ℂ[X])
    (hn : 0 < P.natDegree) :
    ∀ᵐ θ : ℝ, ∀ᵐ h : ℝ,
      (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))) φ) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        |(Complex.exp ((θ : ℂ) * Complex.I) *
          P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) /
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im| := by
  have hdeg : (C Complex.I * P).natDegree = P.natDegree :=
    natDegree_C_mul Complex.I_ne_zero
  filter_upwards [ae_realSlice_ne_zero_general (C Complex.I * P) (by simpa [hdeg] using hn)]
    with θ hθ
  filter_upwards [ae_source_lines_miss_roots P (ne_zero_of_natDegree_gt hn) θ] with h hh
  have hchart : imaginaryPart (C Complex.I *
      sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h) ≠ 0 := by
    have he : imaginaryPart (C Complex.I *
        sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h) =
        realSlice (C Complex.I * P) (Complex.exp ((θ : ℂ) * Complex.I)) h := by
      simp only [realSlice, sourceLinePolynomial, mul_comp, C_comp]
    rw [he]
    exact hθ h
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using
    polynomial_real_angle_integral
      (sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h)
      (by simpa only [sourceLinePolynomial_eval] using hh) hchart

end EHP
end
end

-- ===== EHP.ZeroCountMeasurability =====


section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem le_encard_iff_exists_fin_injective_port {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ Function.Injective f := by
  constructor
  · intro h
    obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    let := (Set.finite_of_encard_eq_coe hte).fintype
    let e := Fintype.equivFinOfCardEq <| ENat.natCast_inj.mp <| (Set.coe_fintypeCard t).trans hte
    exact ⟨Subtype.val ∘ e.symm, fun i ↦ hts (e.symm i).2,
      (Equiv.injective_comp e.symm Subtype.val).mpr Subtype.val_injective⟩
  · rintro ⟨f, hf, hfi⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.card_coe_set_eq] using ENat.card_le_card_of_injective
        (f := fun i : Fin n ↦ (⟨f i, hf i⟩ : s)) (fun _ _ hi ↦ hfi (Subtype.ext_iff.mp hi))


/-- A locally closed subset of a sigma-compact perfectly normal space
has Borel image under a continuous map to a Hausdorff space. -/
theorem measurable_image_closed_inter_open
    {X Y : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : X → Y) (hf : Continuous f) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) : MeasurableSet (f '' (C ∩ U)) := by
  obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hu : U = ⋃ n, (V n)ᶜ := by
    rw [← compl_iInter, ← he, compl_compl]
  have hcover : C ∩ U = ⋃ n : ℕ, ⋃ m : ℕ,
      C ∩ (V n)ᶜ ∩ compactCovering X m := by
    rw [hu]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨hx, n, hn⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering x
      exact ⟨n, m, ⟨hx, hn⟩, hm⟩
    · rintro ⟨n, m, ⟨hx, hn⟩, _⟩
      exact ⟨hx, n, hn⟩
  rw [hcover, image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  rw [image_iUnion]
  apply MeasurableSet.iUnion
  intro m
  exact (((isCompact_compactCovering X m).inter_left
    (hC.inter (hV n).isClosed_compl)).image hf).measurableSet

/-- Geometric zero counts of a continuous real family are measurable
jointly in all parameters. Collisions and identically zero fibers are included. -/
theorem measurable_zero_encard
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℕ∞)) := by
  have hge (k : ℕ) : MeasurableSet {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    let C : Set (A × (Fin k → ℝ)) := {v | ∀ i, F v.1 (v.2 i) = 0}
    let U : Set (A × (Fin k → ℝ)) := {v | Function.Injective v.2}
    have hC : IsClosed C := by
      have he : C = ⋂ i : Fin k, {v : A × (Fin k → ℝ) | F v.1 (v.2 i) = 0} := by
        ext v
        simp [C]
      rw [he]
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      exact hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hU : IsOpen U := by
      have he : U = ⋂ i : Fin k, ⋂ j : Fin k,
          {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} := by
        ext v
        simp [U, Function.Injective]
      rw [he]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i = j
      · simp [hij]
      · have he : {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} =
            {v : A × (Fin k → ℝ) | v.2 i = v.2 j}ᶜ := by
          ext v
          simp [hij]
        rw [he]
        exact (isClosed_eq
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 i) by fun_prop)
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 j) by fun_prop)).isOpen_compl
    have he : {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} =
        Prod.fst '' (C ∩ U) := by
      ext a
      simp only [Set.mem_ofPred_eq, le_encard_iff_exists_fin_injective_port,
        Set.mem_image, Set.mem_inter_iff, C, U]
      constructor
      · rintro ⟨v, hv, hi⟩
        exact ⟨(a, v), ⟨hv, hi⟩, rfl⟩
      · rintro ⟨⟨a', v⟩, ⟨hv, hi⟩, ha⟩
        cases ha
        exact ⟨v, hv, hi⟩
    rw [he]
    exact measurable_image_closed_inter_open Prod.fst continuous_fst C U hC hU
  apply ENat.measurable_iff.mpr
  intro k
  have he : (fun a => {x : ℝ | F a x = 0}.encard) ⁻¹' {(k : ℕ∞)} =
      {a | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} \
      {a | ((k + 1 : ℕ) : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases h : {x : ℝ | F a x = 0}.encard with
    | top => simp
    | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
  rw [he]
  exact (hge k).diff (hge (k + 1))

theorem measurable_zero_count
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℝ≥0∞)) :=
  Measurable.of_discrete.comp (measurable_zero_encard F hF)

end EHP
end
end

-- ===== EHP.DeficitTranslation =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_add (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z + w) = normalProjection θ z + normalProjection θ w := by
  simp [normalProjection, mul_add]

theorem curveIntersectionCount_preimage_translate (S : Set ℂ) (c : ℂ) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => z + c) ⁻¹' S) θ h =
      curveIntersectionCount S θ (h + normalProjection θ c) := by
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h + normalProjection θ c} =
      (fun z : ℂ => z + c) ''
        {z : ℂ | z + c ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨z - c, ⟨by simpa using hz, ?_⟩, by simp⟩
      rw [normalProjection_sub, hh]
      ring
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_add, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | z + c ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (add_left_injective c).encard_image]

theorem missing_intersections_comp_translate (p : ℂ[X]) (c : ℂ) (θ : ℝ) :
    (∫⁻ h : ℝ, ((p.comp (X + C c)).natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} θ h) =
    ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  have hset : {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} =
      (fun z : ℂ => z + c) ⁻¹' {z : ℂ | (p.eval z).im = 0} := by
    ext z
    simp
  simp only [natDegree_comp_translate, hset, curveIntersectionCount_preimage_translate]
  exact lintegral_add_right_eq_self (μ := volume)
    (fun h : ℝ => (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) (normalProjection θ c)

theorem lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ENNReal.ofReal (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  have hh := centered_lineDeficit_crofton (centeredPolynomial p) hm (by simpa [hdeg] using hn) hc
  simpa only [centeredPolynomial, lineDeficit_comp_translate, missing_intersections_comp_translate] using hh

end EHP
end
end

-- ===== EHP.AngularInvariance =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem periodic_setLIntegral (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 < T)
    (hf : Function.Periodic f T) (a b : ℝ) :
    (∫⁻ x in Set.Icc a (a + T), f x) = ∫⁻ x in Set.Icc b (b + T), f x := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have H := IsAddFundamentalDomain.setLIntegral_eq
    (isAddFundamentalDomain_Ioc hT a) (isAddFundamentalDomain_Ioc hT b)
    f hf.map_vadd_zmultiples
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using H

theorem periodic_lintegral_comp_add (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 < T)
    (hf : Function.Periodic f T) (a : ℝ) :
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
  have hm (x : ℝ) : x + a ∈ Set.Icc a (a + T) ↔ x ∈ Set.Icc (0 : ℝ) T := by
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  calc
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) =
        ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f (x + a) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply, hm]
    _ = ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f x :=
      lintegral_add_right_eq_self (μ := volume) _ a
    _ = ∫⁻ x in Set.Icc a (a + T), f x := lintegral_indicator measurableSet_Icc _
    _ = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
      simpa only [zero_add] using periodic_setLIntegral f T hT hf a 0

theorem normalProjection_add_pi (θ : ℝ) (z : ℂ) :
    normalProjection (θ + Real.pi) z = -normalProjection θ z := by
  unfold normalProjection
  have he : -((θ + Real.pi : ℝ) : ℂ) * Complex.I =
      -(θ : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

theorem curveIntersectionCount_add_pi (S : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount S (θ + Real.pi) h = curveIntersectionCount S θ (-h) := by
  unfold curveIntersectionCount
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq, normalProjection_add_pi, neg_eq_iff_eq_neg]

theorem missing_intersections_periodic (S : Set ℂ) (n : ℕ) :
    Function.Periodic (fun θ : ℝ => ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h) Real.pi := by
  intro θ
  simp only [curveIntersectionCount_add_pi]
  exact lintegral_neg_eq_self (μ := volume)
    (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h)

theorem normalProjection_rotation (θ α : ℝ) (z : ℂ) :
    normalProjection (θ + α) (Complex.exp ((α : ℂ) * Complex.I) * z) =
      normalProjection θ z := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  have he : -((θ + α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I =
      -(θ : ℂ) * Complex.I := by push_cast; ring
  rw [he]

theorem curveIntersectionCount_preimage_rotation (S : Set ℂ) (α θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' S) θ h =
      curveIntersectionCount S (θ + α) h := by
  let v := Complex.exp ((α : ℂ) * Complex.I)
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  have heq : {z : ℂ | z ∈ S ∧ normalProjection (θ + α) z = h} =
      (fun z : ℂ => v * z) '' {z : ℂ | v * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨v⁻¹ * z, ⟨by simpa [← mul_assoc, hv] using hz, ?_⟩,
        by simp [hv]⟩
      have he : normalProjection (θ + α) (v * (v⁻¹ * z)) =
          normalProjection θ (v⁻¹ * z) := normalProjection_rotation θ α (v⁻¹ * z)
      simpa only [← mul_assoc, mul_inv_cancel₀ hv, one_mul, hh] using he.symm
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_rotation, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | v * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hv).encard_image]

/-- The average number of missing intersections is invariant under source
rotation. No integrability hypothesis is needed for this nonnegative identity. -/
theorem missing_intersections_rotation (S : Set ℂ) (n : ℕ) (α : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' S) θ h) =
    ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  simp only [curveIntersectionCount_preimage_rotation]
  exact periodic_lintegral_comp_add _ Real.pi Real.pi_pos (missing_intersections_periodic S n) α

end EHP
end
end

-- ===== EHP.AffineCrofton =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))

def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)

theorem tendsto_affineLineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop
        (𝓝 (affineLineDeficit p w₀ u)) :=
  tendsto_nhds_limUnder (exists_affine_line_deficit_limit p hp hn w₀ u hu)

theorem affineLineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) : 0 ≤ affineLineDeficit p w₀ u := by
  obtain ⟨D, hD, hlim⟩ := exists_nonnegative_affine_line_deficit p hp hn w₀ u hu
  rwa [tendsto_nhds_unique (tendsto_affineLineDeficit p hp hn w₀ u hu) hlim]

theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring

theorem affine_line_normalization_data (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (q : ℂ[X]) (α : ℝ), q.Monic ∧ q.natDegree = p.natDegree ∧
      {z : ℂ | (q.eval z).im = 0} =
        (fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' affineRealInverse p w₀ u ∧
      lineDeficit q = affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hvexp : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
    simpa only [hvnorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I v
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  have hqeval (z : ℂ) : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
  refine ⟨q, v.arg, hmon, hdeg, ?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, affineRealInverse, hvexp,
      affine_real_membership _ _ _ hu0, hqeval]
  · have heq (R : ℝ) : inverseLineTruncation q R =
        (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
      ext z
      change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
      rw [hdeg]
      change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
        ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        ring
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [hqeval, ← he]
        simp [inv_mul_cancel₀ hu0, ← mul_assoc]
    have hi : Isometry (fun z : ℂ => v * z) := by
      apply isometry_iff_dist_eq.mpr
      intro z w
      simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
    have hs : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
    have hlen (R : ℝ) : μH[1] (inverseLineTruncation q R) =
        μH[1] (affineLineTruncation p w₀ u R) := by
      rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
      simp [hs.range_eq]
    simp only [lineDeficit, affineLineDeficit, hdeg, hlen]

/-- Crofton's deficit identity for every affine target line, using the
actual target-truncated Hausdorff length and unoriented source lines. -/
theorem affineLineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ENNReal.ofReal (2 * affineLineDeficit p w₀ u) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) - curveIntersectionCount (affineRealInverse p w₀ u) θ h := by
  obtain ⟨q, α, hq, hdeg, hset, hD⟩ := affine_line_normalization_data p hp hn w₀ u hu
  have H := lineDeficit_crofton q hq (by simpa [hdeg] using hn)
  simpa only [hD, hdeg, hset, missing_intersections_rotation] using H

end EHP
end
end

-- ===== EHP.PolynomialAngularCount =====


section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem measurable_polynomialAngularCount (P : ℂ[X]) :
    Measurable (fun v : ℝ × (ℝ × ℝ) => polynomialAngularCount P v.1 v.2.1 v.2.2) := by
  apply measurable_zero_count
  dsimp [Function.uncurry]
  fun_prop

theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]

theorem polynomialAngularCount_ae_le (P : ℂ[X]) (hn : 0 < P.natDegree) (φ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, polynomialAngularCount P φ θ h ≤ P.natDegree := by
  let Q : ℂ[X] := C (Complex.exp (-(φ : ℂ) * Complex.I)) * P
  have hdeg : Q.natDegree = P.natDegree := natDegree_C_mul (Complex.exp_ne_zero _)
  filter_upwards [ae_polynomial_intersection_bound_general Q (by simpa [hdeg] using hn)]
    with θ hθ
  intro h
  have he : polynomialAngularCount P φ θ h =
      curveIntersectionCount {z : ℂ | (Q.eval z).im = 0} θ h := by
    rw [polynomial_intersection_count_eq]
    unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters Q
    simp only [eval_mul, eval_C]
  rw [he, ← hdeg]
  exact hθ h


end EHP
end
end



namespace EHP
open Polynomial
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2 ≤ q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2 ≤ g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP





noncomputable section

open Polynomial MeasureTheory Set

namespace EHP

/-- The derivative of a real slice divided by the degree of the original polynomial. -/
def normalizedSliceDerivative (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (p.natDegree : ℝ)⁻¹ * (realSlice p u h).derivative

/-- Failure to split on a derivative slice costs at least two intersections
of the original inverse image. Repeated roots are counted as single points. -/
theorem intersection_count_le_of_nonsplit_slice_derivative (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (θ h : ℝ) (hs : realSlice p (Complex.exp ((θ:ℂ)*Complex.I)) h ≠ 0)
    (hbad : ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree-2 : ℕ) := by
  let S := realSlice p (Complex.exp ((θ:ℂ)*Complex.I)) h
  have hsplit : ¬ S.derivative.Splits := by
    intro hS
    exact hbad ((Splits.C _).mul hS)
  have hmissing := real_root_count_add_two_le_of_not_splits _ hsplit
  have hR := S.card_roots_toFinset_le_derivative
  have hS := realSlice_natDegree_le p (Complex.exp ((θ:ℂ)*Complex.I)) h
  change S.natDegree ≤ p.natDegree at hS
  have hdeg := Polynomial.natDegree_iterate_derivative S 1
  rw [Function.iterate_one] at hdeg
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast (show S.roots.toFinset.card ≤ p.natDegree-2 by omega)

/-- An angular and height region where all normalized derivative slices fail
to split contributes its full area to the line deficit. -/
theorem lineDeficit_ge_nonsplit_slice_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (region : ℝ → ℝ → Prop)
    [DecidableRel region]
    (hregion : ∀ θ h, region θ h →
      ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if region θ h then (1:ENNReal) else 0) ≤
      ENNReal.ofReal (lineDeficit p) := by
  apply lineDeficit_ge_intersection_bound p hp (by omega) hc
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with ht
  · rw [mul_one]
    exact two_le_missing_of_count_bound _ hn _
      (intersection_count_le_of_nonsplit_slice_derivative p hn θ h (hθ h) (hregion θ h ht))
  · simp

end EHP





noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace EHP

def sliceRectangleIndicator (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0

theorem sliceRectangleIndicator_measurable (a b c d θ : ℝ) :
    Measurable (sliceRectangleIndicator a b c d θ) := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  · have heq : sliceRectangleIndicator a b c d θ = fun _ => 0 := by
      funext h
      simp [sliceRectangleIndicator, ht]
    rw [heq]
    exact measurable_const

theorem lintegral_sliceRectangleIndicator_inner (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => ENNReal.ofReal (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, Real.volume_Ioo]
  · simp [sliceRectangleIndicator, ht]

theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  simp_rw [lintegral_sliceRectangleIndicator_inner]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, Real.volume_Ioo, mul_comm]

/-- Certified open rectangles may be added only when their interiors are
pairwise disjoint. Their boundaries have zero area, so closed-cell
positivity certificates can be used without losing any area. -/
theorem rectangle_area_le_region {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i), F θ h) :
    (∑ i ∈ I, ENNReal.ofReal (b i - a i) * ENNReal.ofReal (d i - c i)) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  classical
  have hsum (θ h : ℝ) : (∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) ≤
      if F θ h then (1 : ℝ≥0∞) else 0 := by
    by_cases hex : ∃ i ∈ I, θ ∈ Set.Ioo (a i) (b i) ∧ h ∈ Set.Ioo (c i) (d i)
    · obtain ⟨i, hi, hθ, hh⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [sliceRectangleIndicator, hθ, hh, hF i hi θ hθ h hh]
      · intro j hj hji
        have hnot : ¬ (θ ∈ Set.Ioo (a j) (b j) ∧ h ∈ Set.Ioo (c j) (d j)) := by
          intro hm
          have hmj : (θ, h) ∈ (Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j)) := hm
          have hmi : (θ, h) ∈ (Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)) := ⟨hθ, hh⟩
          exact Set.disjoint_left.mp (hdis j hj i hi hji) hmj hmi
        by_cases htj : θ ∈ Set.Ioo (a j) (b j)
        · have hhj : h ∉ Set.Ioo (c j) (d j) := fun hhj => hnot ⟨htj, hhj⟩
          simp only [sliceRectangleIndicator, if_pos htj, if_neg hhj]
        · simp [sliceRectangleIndicator, htj]
      · exact fun hni => (hni hi).elim
    · have hz (i : ι) (hi : i ∈ I) : sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h = 0 := by
        by_cases hθ : θ ∈ Set.Ioo (a i) (b i)
        · have hh : h ∉ Set.Ioo (c i) (d i) := fun hh => hex ⟨i, hi, hθ, hh⟩
          simp [sliceRectangleIndicator, hθ, hh]
        · simp [sliceRectangleIndicator, hθ]
      rw [Finset.sum_eq_zero hz]
      exact zero_le
  have hi (θ : ℝ) :
      (∫⁻ h : ℝ, ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h :=
    lintegral_finsetSum I (fun i _ => sliceRectangleIndicator_measurable _ _ _ _ θ)
  have ho (i : ι) : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) := by
    simp_rw [lintegral_sliceRectangleIndicator_inner]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h := by
      simp_rw [hi]
      rw [lintegral_finsetSum I (fun i _ => ho i)]
      apply Finset.sum_congr rfl
      intro i hii
      exact (lintegral_sliceRectangleIndicator _ _ _ _ (hangle i hii).1 (hangle i hii).2).symm
    _ ≤ _ := lintegral_mono (fun θ => lintegral_mono (hsum θ))

theorem certified_rectangles_le_lineDeficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hneg : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i),
      (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0) :
    (∑ i ∈ I, ENNReal.ofReal (b i - a i) * ENNReal.ofReal (d i - c i)) ≤
      ENNReal.ofReal (lineDeficit p) := by
  classical
  exact (rectangle_area_le_region I a b c d _ hangle hdis hneg).trans
    (lineDeficit_ge_cubic_discriminant_area p hp hn hc)

end EHP

namespace EHP
noncomputable section
open Polynomial Complex Finset MeasureTheory
open scoped ENNReal
theorem nonsplit_grid_height_sum_le_lineDeficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p)
    (N : ℕ) (hN : 0<N) (H : ℕ → ℝ)
    (hH : ∀ i < N, 0 ≤ H i)
    (hbad : ∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i → ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits) :
    (2*(Real.pi/N)) * ∑ i ∈ range N, H i ≤ lineDeficit p := by
  classical
  let a := Real.pi/(N:ℝ)
  let bad (θ h : ℝ) := ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp [a]; field_simp
  have hsep (i j : ℕ) (h : i ≠ j) :
      Disjoint ((Set.Ioo ((i:ℝ)*a) ((i+1:ℕ)*a)) ×ˢ Set.Ioo (-(H i)) (H i))
        ((Set.Ioo ((j:ℝ)*a) ((j+1:ℕ)*a)) ×ˢ Set.Ioo (-(H j)) (H j)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨θ,t⟩ hi hj
    rcases lt_or_gt_of_ne h with hij|hji
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hij : ((i+1:ℕ):ℝ) ≤ j)
        ha.le)) (hj.1.1.trans hi.1.2)
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hji : ((j+1:ℕ):ℝ) ≤ i)
        ha.le)) (hi.1.1.trans hj.1.2)
  have h := rectangle_area_le_region (range N)
    (fun i : ℕ => (i:ℝ)*a) (fun i : ℕ => (i+1:ℕ)*a) (fun i => -(H i)) H bad
    (fun i hi => ⟨by positivity, hNa ▸ mul_le_mul_of_nonneg_right
      (by exact_mod_cast mem_range.mp hi : ((i+1:ℕ):ℝ) ≤ N) ha.le⟩)
    (fun i _ j _ hij => hsep i j hij)
    (fun i hi θ hθ t ht => hbad i (mem_range.mp hi) (by linarith only [ht.1,ht.2])
      θ ⟨hθ.1.le,hθ.2.le⟩ t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
  have harea := h.trans (lineDeficit_ge_nonsplit_slice_area p hp hn hc bad (fun _ _ hb => hb))
  have hone (i : ℕ) (hi : i ∈ range N) :
      ENNReal.ofReal (((i+1:ℕ):ℝ)*a - i*a) * ENNReal.ofReal (H i- -H i) =
        ENNReal.ofReal (2*a*H i) := by
    have he : ((i+1:ℕ):ℝ)*a-i*a = a := by push_cast; ring
    rw [he,←ENNReal.ofReal_mul ha.le]; congr 1; ring
  rw [sum_congr rfl hone, ←ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (by positivity) (hH i (mem_range.mp hi))),
    ←mul_sum] at harea
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp harea

end
end EHP

open EHP Polynomial MeasureTheory Filter Set
open scoped ENNReal

namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Finset Complex
open scoped ENNReal
theorem lintegral_Icc_translate (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Icc a b, f (x+c)) = ∫⁻ x in Icc (a+c) (b+c), f x := by
  have hm (x : ℝ) : x+c ∈ Icc (a+c) (b+c) ↔ x ∈ Icc a b := by
    simp only [Set.mem_Icc, add_le_add_iff_right]
  calc
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f (x+c) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply,hm]
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f x :=
      lintegral_add_right_eq_self (μ:=volume) _ c
    _ = _ := lintegral_indicator measurableSet_Icc _

theorem lintegral_Icc_double (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  ≤  T) :
    (∫⁻ x in Icc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Icc (0:ℝ) T, f x) +
      ∫⁻ x in Icc (0:ℝ) T, f (x+T) := by
  have hs : (∫⁻ x in Ioc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Ioc (0:ℝ) T, f x) + ∫⁻ x in Ioc T (2*T), f x := by
    rw [← Ioc_union_Ioc_eq_Ioc hT (by linarith : T  ≤  2*T),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have ht := lintegral_Icc_translate f 0 T T
  rw [zero_add,show T+T=2*T by ring] at ht
  rw [ht]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using hs

theorem lintegral_Ioi_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f (-h)) = ∫⁻ h in Iio (0:ℝ), f h := by
  calc
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f (-h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      simp only [Set.indicator_apply,Set.mem_Ioi,Set.mem_Iio,neg_lt_zero]
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f h :=
      lintegral_neg_eq_self (μ:=volume) _
    _ = _ := lintegral_indicator measurableSet_Iio _

theorem lintegral_Ioi_add_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f h) + (∫⁻ h in Ioi (0:ℝ), f (-h)) =
      ∫⁻ h : ℝ, f h := by
  rw [lintegral_Ioi_comp_neg,Measure.restrict_congr_set Iio_ae_eq_Iic]
  simpa only [compl_Ioi] using lintegral_add_compl f (A:=Ioi (0:ℝ)) measurableSet_Ioi

private theorem adjacent_interval_integrals (f : ℝ → ℝ≥0∞) {a b : ℝ} (ha : 0  ≤  a) (hb : a  ≤  b) :
    (∫⁻ x in Icc (0:ℝ) b, f x) =
      (∫⁻ x in Icc (0:ℝ) a, f x) + ∫⁻ x in Icc a b, f x := by
  have h : (∫⁻ x in Ioc (0:ℝ) b, f x) =
      (∫⁻ x in Ioc (0:ℝ) a, f x) + ∫⁻ x in Ioc a b, f x := by
    rw [←Ioc_union_Ioc_eq_Ioc ha hb,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using h

/-- All equally spaced translates of one closed interval partition the
longer interval up to finitely many endpoints. -/
theorem lintegral_Icc_integer_multiple (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  ≤  T) (m : ℕ) :
    (∫⁻ x in Icc (0:ℝ) ((m:ℝ)*T), f x) =
      ∑ i ∈ Finset.range m, ∫⁻ x in Icc (0:ℝ) T, f (x+(i:ℝ)*T) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0:ℝ) ≤ m*T := mul_nonneg (Nat.cast_nonneg _) hT
    have e := lintegral_Icc_translate f 0 T ((m:ℝ)*T)
    rw [zero_add,add_comm T _] at e
    rw [Nat.cast_succ,add_mul,one_mul,adjacent_interval_integrals f hm (le_add_of_nonneg_right hT),
      ih,Finset.sum_range_succ,e]

theorem paired_height_integral_lower (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    {H₂ H₁ : ℝ} (h₂ : 0  ≤  H₂) (h₁ : H₂  ≤  H₁)
    (both : ∀ h ∈ Ioc 0 H₂, 2  ≤  F h + F (-h))
    (one : ∀ h ∈ Ioc H₂ H₁, 1  ≤  F h + F (-h)) :
    ENNReal.ofReal (H₂+H₁)  ≤  ∫⁻ h : ℝ, F h := by
  classical
  let J (b : ℝ) := (Ioc (0:ℝ) b).indicator (fun _ => (1:ℝ≥0∞))
  have hJ (b : ℝ) : Measurable (J b) := measurable_const.indicator measurableSet_Ioc
  have intJ (b : ℝ) : (∫⁻ h : ℝ, J b h) = ENNReal.ofReal b := by
    simp [J,lintegral_indicator measurableSet_Ioc,Real.volume_Ioc]
  calc
    _ = ∫⁻ h : ℝ, J H₂ h + J H₁ h := by
      rw [lintegral_add_left (hJ H₂),intJ,intJ,ENNReal.ofReal_add h₂ (h₂.trans h₁)]
    _  ≤  ∫⁻ h in Ioi (0:ℝ), F h + F (-h) := by
      rw [←lintegral_indicator measurableSet_Ioi]
      apply lintegral_mono
      intro h
      by_cases hpos : 0<h
      · rw [indicator_of_mem (show h ∈ Ioi (0:ℝ) from hpos)]
        by_cases hs : h ≤ H₂
        · have hs₁ : h∈Ioc 0 H₂ := ⟨hpos,hs⟩
          have hs₂ : h∈Ioc 0 H₁ := ⟨hpos,hs.trans h₁⟩
          simpa [J,hs₁,hs₂,one_add_one_eq_two] using both h hs₁
        · have hs₁ : h∉Ioc 0 H₂ := fun hh => hs hh.2
          by_cases hl : h ≤ H₁
          · have hs₂ : h∈Ioc 0 H₁ := ⟨hpos,hl⟩
            simpa [J,hs₁,hs₂] using one h ⟨lt_of_not_ge hs,hl⟩
          · have hs₂ : h∉Ioc 0 H₁ := fun hh => hl hh.2
            simp [J,hs₁,hs₂]
      · have hneg (b : ℝ) : h∉Ioc 0 b := fun hh => hpos hh.1
        simp [J,hneg]
    _ = _ := by rw [lintegral_add_left hF,lintegral_Ioi_add_comp_neg]

theorem angle_count_zero_eq (P : ℂ[X]) (θ h : ℝ) :
    polynomialAngularCount P 0 θ h = curveIntersectionCount {z : ℂ | (P.eval z).im = 0} θ h := by
  rw [polynomial_intersection_count_eq]
  simp only [polynomialAngularCount,targetAngleCount,sliceIntersectionParameters,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul]
theorem paired_grid_count_lower
    (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hc : IsCentered p)
    (N : ℕ) (hN : 0<N) (H₂ H₁ : ℕ → ℝ) (hH : ∀ i<N, 0 ≤ H₂ i ∧ H₂ i ≤ H₁ i)
    (bad : ℝ → ℝ → Prop)
    (cert : ∀ θ h, bad θ h → curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h  ≤  (p.natDegree-2:ℕ))
    (strips : ∀ i<N, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      (∀ h ∈ Ioc 0 (H₂ i), bad θ h ∧ bad θ (-h)) ∧
      (∀ h ∈ Ioc (H₂ i) (H₁ i), bad θ h ∨ bad θ (-h))) :
    (Real.pi/N)*∑ i ∈ range N, (H₂ i+H₁ i)  ≤  lineDeficit p := by
  classical
  let F (θ h : ℝ) : ℝ≥0∞ := if polynomialAngularCount p 0 θ h  ≤  (p.natDegree-2:ℕ) then 1 else 0
  have meas (θ : ℝ) : Measurable (F θ) := by
    have hm : Measurable (fun h : ℝ => polynomialAngularCount p 0 θ h) := by
      simpa only [Function.comp_def] using! (measurable_polynomialAngularCount p).comp
        (show Measurable (fun h : ℝ => ((0:ℝ),θ,h)) by fun_prop)
    exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const
  have total := lineDeficit_ge_intersection_bound p hp (by omega) hc F (by
    filter_upwards with θ
    intro h
    rw [←angle_count_zero_eq]
    dsimp only [F]
    split_ifs with hb
    · simpa only [mul_one] using two_le_missing_of_count_bound _ hn _ hb
    · simp)
  have hit {θ h : ℝ} (hb : bad θ h) : F θ h=1 := by
    exact if_pos (by rw [angle_count_zero_eq]; exact cert θ h hb)
  let a := Real.pi/(N:ℝ)
  have ha : 0<a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have cell (i : ℕ) (hi : i<N) (θ : ℝ) (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a)) :
      ENNReal.ofReal (H₂ i+H₁ i)  ≤  ∫⁻ h : ℝ, F θ h := by
    obtain ⟨both,one⟩ := strips i hi θ hθ
    apply paired_height_integral_lower (F θ) (meas θ) (hH i hi).1 (hH i hi).2
    · intro h hh
      obtain ⟨hp',hn'⟩ := both h hh
      rw [hit hp',hit hn']
      norm_num
    · intro h hh
      rcases one h hh with h|h
      · rw [hit h]; exact le_self_add
      · rw [hit h]; exact le_add_self
  have integral : ENNReal.ofReal (a*∑ i ∈ range N, (H₂ i+H₁ i))  ≤ 
      ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, F θ h := by
    conv_rhs => rw [←hNa,lintegral_Icc_integer_multiple _ a ha.le N]
    rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg ha.le
      (add_nonneg (hH i (mem_range.mp hi)).1 ((hH i (mem_range.mp hi)).1.trans (hH i (mem_range.mp hi)).2)))]
    apply sum_le_sum
    intro i hi
    calc
      _ = ∫⁻ x in Icc (0:ℝ) a, ENNReal.ofReal (H₂ i+H₁ i) := by
        rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_mul ha.le,mul_comm]
      _  ≤  _ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        apply cell i (mem_range.mp hi)
        simp only [Set.mem_Icc,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ht ⊢
        exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp (integral.trans total)


end
end EHP

open EHP Polynomial MeasureTheory Set Filter
open scoped ENNReal

namespace EHP
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
private theorem lintegral_grid_floor (F : ℝ → ℝ≥0∞) (a : ℝ) (ha : 0  ≤  a)
    (N : ℕ) (v : ℕ → ℝ≥0∞)
    (bound : ∀ i < N, ∀ x ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a), v i  ≤  F x) :
    ENNReal.ofReal a * ∑ i ∈ range N, v i  ≤ 
      ∫⁻ x in Icc (0:ℝ) ((N:ℝ)*a), F x := by
  rw [lintegral_Icc_integer_multiple F a ha N, mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    ENNReal.ofReal a * v i = ∫⁻ x in Ioo (0:ℝ) a, v i := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _  ≤  ∫⁻ x in Ioo (0:ℝ) a, F (x + (i:ℝ)*a) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      apply bound i (mem_range.mp hi)
      simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx ⊢
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]


end EHP

open EHP Polynomial MeasureTheory Filter Set Finset
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro Q hQ hd hc mass hmass rows
  let B (θ h : ℝ) : ℝ≥0∞ := if curveIntersectionCount {z : ℂ | (Q.eval z).im = 0} θ h ≤ 4 then 1 else 0
  have hrows : ∀ (i : ℕ), i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ → ℕ, mass i ≤ ∑ j ∈ range 64, c j ∧
      ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
      (c j:ℝ≥0∞) ≤ B θ h + B θ (-h) := by
    simpa [B,curveIntersectionCount,normalProjection] using rows
  have meas (θ : ℝ) : Measurable (B θ) := by
    have hm : Measurable (fun h : ℝ => polynomialAngularCount Q 0 θ h) := by
      simpa only [Function.comp_def] using! (measurable_polynomialAngularCount Q).comp
        (show Measurable (fun h : ℝ => ((0:ℝ),θ,h)) by fun_prop)
    unfold B
    simp only [←angle_count_zero_eq]
    exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const
  let W (θ : ℝ) := ∫⁻ h in Ioi (0:ℝ), B θ h + B θ (-h)
  have height (i : ℕ) (hi : i < 256) (t : ℝ)
      (ht : t∈Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256))) :
      ENNReal.ofReal (1/128:ℝ) * (mass i:ℝ≥0∞) ≤ W t := by
    obtain ⟨c,hc',cells⟩ := hrows i hi t ht
    have num : (mass i:ℝ≥0∞) ≤ ∑ j ∈ range 64, (c j:ℝ≥0∞) := by exact_mod_cast hc'
    refine (mul_le_mul_right num _).trans ?_
    apply (lintegral_grid_floor (fun h => B t h + B t (-h)) (1/128:ℝ) (by positivity) 64
      (fun j => (c j:ℝ≥0∞)) cells).trans
    change _ ≤ ∫⁻ h in Ioi (0:ℝ), B t h + B t (-h)
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have ang := lintegral_grid_floor W (Real.pi/256) (by positivity) 256
    (fun i => ENNReal.ofReal (1/128:ℝ) * (mass i:ℝ≥0∞)) height
  have eq : ((256:ℕ):ℝ)*(Real.pi/256) = Real.pi := by ring
  rw [eq] at ang
  have eqW (t : ℝ) : W t = ∫⁻ h : ℝ, B t h := by
    unfold W
    rw [lintegral_add_left (meas t),lintegral_Ioi_add_comp_neg]
  have sum : (7615:ℝ≥0∞) ≤ ∑ i ∈ range 256, (mass i:ℝ≥0∞) := by exact_mod_cast hmass
  have lower : ENNReal.ofReal (Real.pi/256*(7615/128)) ≤
      ENNReal.ofReal (Real.pi/256) * ∑ i ∈ range 256, ENNReal.ofReal (1/128:ℝ)*(mass i:ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by positivity),←mul_sum]
    refine mul_le_mul_right ?_ _
    rw [show (7615/128:ℝ) = (1/128:ℝ)*7615 by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
    exact mul_le_mul_right sum _
  have res := lower.trans ang
  simp only [eqW] at res
  simpa [B,curveIntersectionCount,normalProjection] using res
