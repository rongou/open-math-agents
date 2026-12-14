import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

noncomputable section
section





open MvPolynomial
open scoped BigOperators

namespace EHP

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption

theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt

end EHP

end
section


/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/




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
section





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
section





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
section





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
section





open Polynomial

namespace EHP

/-- A global maximizer, with the admissible degree and leading coefficient
included in its definition. This predicate does not assert existence. -/
def IsMaximizer (n : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p

theorem isExtremalForm_of_single_unit_critical_value (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    IsExtremalForm p.natDegree p := by
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hn v hc
  refine ⟨z₀, -v, by simpa using hv, ?_⟩
  simpa [extremalPolynomial] using hz₀

theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀

/-- The exact algebraic last step of the length comparison. Its hypothesis
about a dominating polynomial is explicit and remains an analytic obligation. -/
theorem comparison_of_dominating_single_critical_value
    (n : ℕ) (hn : 0 < n) (p q : ℂ[X])
    (hq : q.Monic) (hqn : q.natDegree = n) (hdom : length p ≤ length q)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint q ζ → q.eval ζ = v) :
    length p ≤ length (model n) := by
  have hform := isExtremalForm_of_single_unit_critical_value q hq (by omega) v hv hc
  rw [hqn] at hform
  exact hdom.trans_eq (length_eq_model_of_isExtremalForm hn hform)

/-- A polynomial attaining the model length is a maximizer once the
global inequality has been established. The inequality is not assumed silently. -/
theorem isMaximizer_of_model_equality
    (hmain : MainInequality) (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hpn : p.natDegree = n) (heq : length p = length (model n)) :
    IsMaximizer n p := by
  refine ⟨hp, hpn, fun q hq hqn => ?_⟩
  rw [heq]
  exact hmain n q hn hq hqn

end EHP

end
section





open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coefficient convergence in a fixed degree allows each root of the limit,
including a multiple root, to be approached by roots of the sequence.
No continuous labeling of all roots is assumed. -/
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero

/-- Evaluation is continuous when the coefficients and evaluation points
converge and all degrees are bounded by one fixed integer. -/
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)

/-- A monic normalization of the derivative, used only in positive degree. -/
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative

theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]

theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]

theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]

theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩

/-- The critical-value bound is sequentially closed in fixed monic degree;
multiple critical points are included. -/
theorem critical_value_bound_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℝ) (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ M := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto he.norm (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))

theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))

/-- The contradiction limit in the compactness argument: a centered monic
limit with vanishing critical values must be the power map. -/
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit

end EHP

end
section





open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coordinates for all monic degree-`n` polynomials; centering is the
vanishing of the final entry. -/
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a

theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a

theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a

theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]

theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]

theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const

theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff

theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]

theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]

/-- The coefficient-space set occurring in the critical compactness lemma. -/
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}

theorem isClosed_criticalBoundedCoefficients (n : ℕ) (hn : 0 < n) (M : ℝ) :
    IsClosed (criticalBoundedCoefficients n M) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a v hv hlim
  have hc : ∀ j, Tendsto (fun k => (monicFromCoefficients n (a k)).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  refine ⟨?_, ?_⟩
  · change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a k)).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using (hv k).1
    exact tendsto_nhds_unique (hc (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  · exact fun ζ hζ => critical_value_bound_of_coeff_tendsto
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a k))
      (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
      (fun k => monicFromCoefficients_monic n (a k))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hc M
      (fun k => (hv k).2) hζ

/-- A uniform nonzero critical-value bound on the normalized coefficient
sphere. This is the qualitative estimate needed for properness. -/
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv

end EHP

end
section





open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))

theorem norm_le_of_monic_eval_le_one (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ‖z‖ ≤ C₀ + 2 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + 1, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + 1
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  have HR : ‖z‖ ≤ (B : ℝ) + 1 := by exact_mod_cast H
  change ‖z‖ ≤ (C₀ + 1) + 1 at HR
  linarith

/-- A coefficient-convergent sequence of monic polynomials of one fixed
positive degree has all unit lemniscates in one fixed source disk. -/
theorem exists_uniform_lemniscate_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z, z ∈ lemniscate (P k) → ‖z‖ ≤ B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro k z hz
  apply norm_le_of_monic_eval_le_one (P k) (hP k) (by rw [hd k]; exact hn) C₀ hC.le
  · intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · exact le_of_eq hz

end EHP

end
section





open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H

/-- A fixed bounded target disk has a common bounded inverse image for
the entire coefficient-convergent monic sequence and its limit. -/
theorem exists_uniform_sublevel_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hp : p.Monic) (hdp : p.natDegree = n)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ (∀ k z, ‖(P k).eval z‖ ≤ R → ‖z‖ < B) ∧
      ∀ z, ‖p.eval z‖ ≤ R → ‖z‖ < B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  have hlimit : ‖fun j : Fin n => p.coeff j‖ ≤ C₀ :=
    le_of_tendsto ha.norm (Eventually.of_forall (fun k => hbound (a k) ⟨k, rfl⟩))
  refine ⟨C₀ + R + 2, by linarith, ?_, ?_⟩
  · intro k z hz
    apply (norm_le_of_monic_eval_le (P k) (hP k) (by rw [hd k]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · intro z hz
    apply (norm_le_of_monic_eval_le p hp (by rw [hdp]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hdp] at hj
    exact (norm_le_pi_norm (fun j : Fin n => p.coeff j) ⟨j, hjn⟩).trans hlimit

end EHP

end
section





open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/-- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂

theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (ht : ‖t‖ < 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow

end EHP

end
section





open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩

/-- The inverse partial derivative is uniformly bounded on each compact
parameter subdisk. Nonvanishing is derived from the critical-value bound. -/
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)

end EHP

end
section





open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Entire Picard iterates are obtained by integrating at each step.
Convergence is a separate assertion below. -/
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z

theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)

theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring

end EHP

end
section





open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  · funext k z
    simp only [Pi.add_apply]
    rw [Finset.sum_range_sub (fun i => F i z), hinit]
    abel
  · rfl

/-- Complex local existence is obtained from entire Picard iterates and
locally uniform convergence of both the functions and their derivatives. -/
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))

theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩

end EHP

end
section





open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))

theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H

theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0

end EHP

end
section





open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- On a bounded set of initial states an entire vector field has a
uniform positive complex existence radius. -/
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H

theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩

end EHP

end
section





open Metric Filter Set
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'

theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H

/-- Uniform local existence extends a bounded solution on a disk by a
fixed positive amount. Agreement on overlaps follows from uniqueness. -/
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩

end EHP

end
section





open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- An a priori bound on all smaller disks gives complex existence on
the prescribed disk; no continuation theorem is assumed. -/
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k

/-- Boundedness on each compact parameter subdisk yields a solution on
the open unit disk. -/
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)

end EHP

end
section





namespace EHP

theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)

end EHP

end
section





open MvPolynomial Metric Set
open scoped Topology

namespace EHP

/-- Introducing the reciprocal of the partial derivative makes the
implicit-function differential equation an entire polynomial system. -/
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]

theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))

theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz

/-- A bounded implicit root and reciprocal partial derivative extend
holomorphically throughout the disk. The bounds are hypotheses to be
verified from the particular polynomial, not added axioms. -/
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq

end EHP

end
section





open MvPolynomial Metric Set Filter
open scoped Topology

namespace EHP

def implicitRootState (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![z, g z, (bivariateEval (pderiv 1 P) z (g z))⁻¹]

theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt

theorem implicitRootState_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt (implicitRootState P g)
      (implicitPolynomialVectorField P (implicitRootState P g z)) z := by
  have hd := implicit_root_hasDerivAt P g b z hg heq hne
  have hQ := bivariateEval_hasDerivAt (pderiv 1 P) (fun t => t) g 1 _ z
    (hasDerivAt_id z) hd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [implicitRootState, implicitPolynomialVectorField] using! hasDerivAt_id z
  · simpa [implicitRootState, implicitPolynomialVectorField] using hd
  · convert! hQ.inv hne using 1
    simp [implicitRootState, implicitPolynomialVectorField, mul_one, inv_pow, div_eq_mul_inv]
    ring

/-- Analytic branches over a connected parameter domain cannot collide
where the partial derivative in the root variable is nonzero. -/
theorem polynomial_implicit_root_unique (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (b : ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hgP : ∀ z ∈ U, bivariateEval P z (g z) = b)
    (hhP : ∀ z ∈ U, bivariateEval P z (h z) = b)
    (hgQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (g z) ≠ 0)
    (hhQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (h z) ≠ 0)
    (c : ℂ) (hc : c ∈ U) (hgh : g c = h c) : EqOn g h U := by
  have H := holomorphic_ode_unique_at (implicitPolynomialVectorField P)
    (implicitPolynomialVectorField_analytic P) (implicitRootState P g) (implicitRootState P h)
    U hU hUc c hc
    (fun z hz => implicitRootState_hasDerivAt P g b z (hg z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hgP) (hgQ z hz))
    (fun z hz => implicitRootState_hasDerivAt P h b z (hh z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hhP) (hhQ z hz))
    (by simp only [implicitRootState, hgh])
  intro z hz
  exact congrArg (fun x : Fin 3 → ℂ => x 1) (H hz)

end EHP

end
section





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
section





open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    (by norm_num) hinit
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩

theorem homogenizedPolynomial_homogeneous (p : ℂ[X]) (s t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) (s * t) (s * y) =
      s ^ p.natDegree * bivariateEval (homogenizedPolynomial p) t y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
  calc
    p.coeff j * (s * t) ^ (p.natDegree - j) * (s * y) ^ j =
        s ^ (p.natDegree - j + j) * (p.coeff j * t ^ (p.natDegree - j) * y ^ j) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hjn]

/-- The n branches determined at infinity stay distinct throughout the
exterior disk; this rules out a hidden sheet-multiplicity assumption. -/
theorem exterior_multiplier_rotated_branch_eq (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (ω : ℂ) (hω : ω ^ p.natDegree = 1) (t : ℂ) (ht : ‖t‖ < 1)
    (he : g t = ω * g (t / ω)) : ω = 1 := by
  have hωnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω hn.ne'
  have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hω; exact zero_ne_one hω
  have hdiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z / ω ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hωnorm, div_one] using hz
  let h : ℂ → ℂ := fun z => ω * g (z / ω)
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := by
    intro z hz
    have hd : AnalyticAt ℂ (fun z : ℂ => z / ω) z :=
      analyticAt_id.div analyticAt_const hω0
    exact analyticAt_const.mul ((hga _ (hdiv z hz)).comp
      (f := fun z : ℂ => z / ω) (x := z) hd)
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      bivariateEval (homogenizedPolynomial p) z (h z) = 1 := by
    have H := homogenizedPolynomial_homogeneous p ω (z / ω) (g (z / ω))
    have hez : ω * (z / ω) = z := by field_simp
    rw [hez, hω, hg _ (hdiv z hz), one_mul] at H
    exact H
  have H := polynomial_implicit_root_unique (homogenizedPolynomial p) g h 1
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hga hha hg hh
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (g z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hg z hz))
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (h z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hh z hz))
    t (by simpa only [mem_ball, dist_zero_right] using ht) he
  have H0 := H (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)
  simpa only [h, hg0, zero_div, mul_one] using H0.symm

end EHP

end
section





open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹

theorem inverseFromMultiplier_analyticAt (g : ℂ → ℂ) (w : ℂ) (hw : 1 < ‖w‖)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticAt ℂ (inverseFromMultiplier g) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw0
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  exact analyticAt_id.mul ((hg _ ht).comp hi)

theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'


end EHP

end
section





open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt

/-- A nonvanishing holomorphic function on a disk with value one at
the center has a holomorphic square root normalized to one there. -/
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]


end EHP

end
section





open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)

theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring

theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm

theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp

/-- The square root entering the exterior coefficient formula is an
actual analytic function on the disk. Its constant and linear terms
are fixed by normalization, and no branch is selected pointwise. -/
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩

end EHP

end

open Polynomial
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro q hq hd hc hu
  have hn : 0 < q.natDegree := by omega
  obtain ⟨g,hg0,hga,hgp⟩ := EHP.exists_exterior_multiplier_on_unitDisk q hq hn
    (fun z hz => (hu z hz).le)
  have hg := fun t ht => (hgp t ht).1
  obtain ⟨H,hH0,_,hHa,hHp⟩ := EHP.exists_exterior_jacobian_square_root q hn g hg0 hga hg
  refine ⟨g,H,hg0,hga,?_,hH0,hHa,fun t ht => (hHp t ht).1⟩
  intro t ht
  have hh := hg t ht
  simp only [EHP.homogenizedPolynomial, EHP.bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  rw [← hh, ← hd]
  symm
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))
  · intro k hk hnk
    rw [notMem_support_iff.mp hnk, zero_mul, zero_mul]
