import OMAStatements.S_mo_45511

/-!
# Reduction of MathOverflow 45511 (Density of values of polynomials in two variables)

Credit: @bigdegenenergy

Let `f(x, y) ∈ ℚ[x, y]` satisfy `f(ℤ × ℤ) ⊆ ℕ` and let `d = f.totalDegree`.
In this reduction we establish two structural constraints directly:
1. The leading homogeneous component `f_d = MvPolynomial.homogeneousComponent d f` is
   everywhere nonnegative on `ℝ²` (via scaling along integer rays, clearing denominators,
   and density of `ℚ²` in `ℝ²`).
2. Consequently `d = f.totalDegree` is necessarily even, and when `d = 0` (`f` constant)
   the counting function satisfies `valueCount f n ≤ 1 = O(n / sqrt (log n))`.

This partitions the remaining nonconstant polynomials (`d ∈ {2, 4, 6, ...}`) into three
disjoint, mathematically natural regimes:
- `H1` (provable special case): Coercive higher-degree polynomials (`4 ≤ f.totalDegree`
  whose leading homogeneous form is strictly positive on `ℝ² \ {(0, 0)}`), where
  compactness of the unit sphere gives `valueCount f n = O(n^(1/2)) = O(n / sqrt (log n))`.
- `H2` (open remainder, quadratic regime): Degree-2 polynomials (`f.totalDegree = 2`),
  governed by the Bernays-Landau theorem on integers represented by binary quadratic forms.
- `H3` (open remainder, degenerate higher-degree regime): Higher-degree polynomials
  (`4 ≤ f.totalDegree`) whose leading homogeneous form vanishes on some nonzero real vector
  (including polynomial-automorphism images of quadratics such as `(x^2 - y)^2 + x^2` as
  well as genuinely degenerate higher-degree polynomials).
-/

namespace OMA.R_mo_45511_R1

open Filter Asymptotics

lemma eval₂_homogeneous_smul {S : Type*} [CommSemiring S] (g : ℚ →+* S)
    (q : MvPolynomial (Fin 2) ℚ) {n : ℕ} (hq : q.IsHomogeneous n) (t u v : S) :
    MvPolynomial.eval₂ g ![t * u, t * v] q = t ^ n * MvPolynomial.eval₂ g ![u, v] q := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : n = ∑ i ∈ d.support, d i := hq.degree_eq_sum_deg_support hd
  have hprod :
      (∏ i ∈ d.support, (![t * u, t * v] i) ^ d i) =
        t ^ n * ∏ i ∈ d.support, (![u, v] i) ^ d i := by
    have hpt : ∀ i : Fin 2, (![t * u, t * v] i) ^ d i = t ^ d i * (![u, v] i) ^ d i := by
      intro i
      fin_cases i <;> simp [mul_pow]
    calc
      (∏ i ∈ d.support, (![t * u, t * v] i) ^ d i)
          = ∏ i ∈ d.support, (t ^ d i * (![u, v] i) ^ d i) := by
              refine Finset.prod_congr rfl fun i _ => hpt i
      _ = (∏ i ∈ d.support, t ^ d i) * ∏ i ∈ d.support, (![u, v] i) ^ d i :=
            Finset.prod_mul_distrib
      _ = t ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, (![u, v] i) ^ d i := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = t ^ n * ∏ i ∈ d.support, (![u, v] i) ^ d i := by
            rw [← hdeg]
  rw [hprod, ← mul_assoc, mul_comm (g (q.coeff d)) (t ^ n), mul_assoc]

lemma aeval_homogeneousComponent_smul (f : MvPolynomial (Fin 2) ℚ) (i : ℕ) (t u v : ℝ) :
    MvPolynomial.aeval ![t * u, t * v] (MvPolynomial.homogeneousComponent i f) =
      t ^ i * MvPolynomial.aeval ![u, v] (MvPolynomial.homogeneousComponent i f) := by
  simp only [MvPolynomial.aeval_def]
  exact eval₂_homogeneous_smul (algebraMap ℚ ℝ) _
    (MvPolynomial.homogeneousComponent_isHomogeneous i f) t u v

lemma aeval_rat_eq_cast_eval (q : MvPolynomial (Fin 2) ℚ) (a b : ℚ) :
    MvPolynomial.aeval ![(a : ℝ), (b : ℝ)] q = ((MvPolynomial.eval ![a, b] q : ℚ) : ℝ) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i <;> simp

lemma aeval_int_eq_cast_evalAt (f : MvPolynomial (Fin 2) ℚ) (x y : ℤ) :
    MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] f = ((OMA.S_mo_45511.evalAt f x y : ℚ) : ℝ) := by
  simpa [OMA.S_mo_45511.evalAt] using aeval_rat_eq_cast_eval f (x : ℚ) (y : ℚ)

lemma continuous_aeval_pair (q : MvPolynomial (Fin 2) ℚ) :
    Continuous (fun p : ℝ × ℝ => MvPolynomial.aeval ![p.1, p.2] q) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd
  have h2 : Continuous (fun w : Fin 2 → ℝ => MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) q)) :=
    MvPolynomial.continuous_eval _
  have hcomp : Continuous (fun p : ℝ × ℝ =>
      MvPolynomial.eval ![p.1, p.2] (MvPolynomial.map (algebraMap ℚ ℝ) q)) := h2.comp h1
  refine hcomp.congr fun p => ?_
  simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]

lemma homogeneousComponent_totalDegree_ne_zero {f : MvPolynomial (Fin 2) ℚ}
    (hd : 1 ≤ f.totalDegree) :
    MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
  intro hzero
  have hsum : f = ∑ i ∈ Finset.range f.totalDegree, MvPolynomial.homogeneousComponent i f := by
    have h := (MvPolynomial.sum_homogeneousComponent (φ := f)).symm
    rwa [Finset.sum_range_succ, hzero, add_zero] at h
  have hle : (∑ i ∈ Finset.range f.totalDegree, MvPolynomial.homogeneousComponent i f).totalDegree ≤
      f.totalDegree - 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
    have hi' : i < f.totalDegree := Finset.mem_range.mp hi
    exact ((MvPolynomial.homogeneousComponent_isHomogeneous i f).totalDegree_le).trans (by omega)
  rw [← hsum] at hle
  omega

lemma aeval_homogeneousComponent_totalDegree_nonneg_int {f : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ)) (x y : ℤ) :
    0 ≤ MvPolynomial.aeval ![(x : ℝ), (y : ℝ)]
      (MvPolynomial.homogeneousComponent f.totalDegree f) := by
  set d := f.totalDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hcomp0 : MvPolynomial.homogeneousComponent 0 f = f := by
      have h := MvPolynomial.sum_homogeneousComponent (φ := f)
      simpa [d, hd0] using h
    have hconst := aeval_homogeneousComponent_smul f 0 0 (x : ℝ) (y : ℝ)
    simp only [zero_mul, pow_zero, one_mul] at hconst
    rw [hcomp0] at hconst
    obtain ⟨m, hm⟩ := hf 0 0
    have h00 : 0 ≤ MvPolynomial.aeval ![(0 : ℝ), (0 : ℝ)] f := by
      have heq := aeval_int_eq_cast_evalAt f 0 0
      simp only [Int.cast_zero] at heq
      rw [heq, hm]
      exact Nat.cast_nonneg m
    change 0 ≤ MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent d f)
    rw [hd0, hcomp0, ← hconst]
    exact h00
  · by_contra hneg
    push Not at hneg
    set c : ℝ := MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent d f)
    set B : ℝ := ∑ i ∈ Finset.range d,
      |MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent i f)|
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hc_neg : 0 < -c := neg_pos.mpr hneg
    obtain ⟨k, hk⟩ := exists_nat_gt (B / (-c) + 1)
    have hk_pos_real : (1 : ℝ) < (k : ℝ) := by
      have hdiv : 0 ≤ B / (-c) := div_nonneg hB_nonneg hc_neg.le
      linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := hk_pos_real.le
    obtain ⟨m, hm⟩ := hf ((k : ℤ) * x) ((k : ℤ) * y)
    have hval_nonneg : 0 ≤ MvPolynomial.aeval ![(k : ℝ) * (x : ℝ), (k : ℝ) * (y : ℝ)] f := by
      have heq := aeval_int_eq_cast_evalAt f ((k : ℤ) * x) ((k : ℤ) * y)
      simp only [Int.cast_mul, Int.cast_natCast] at heq
      rw [heq, hm]
      exact Nat.cast_nonneg m
    have hdecomp :
        MvPolynomial.aeval ![(k : ℝ) * (x : ℝ), (k : ℝ) * (y : ℝ)] f =
          (∑ i ∈ Finset.range d,
            (k : ℝ) ^ i * MvPolynomial.aeval ![(x : ℝ), (y : ℝ)]
              (MvPolynomial.homogeneousComponent i f)) +
            (k : ℝ) ^ d * c := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := f)]
      rw [map_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact aeval_homogeneousComponent_smul f i (k : ℝ) (x : ℝ) (y : ℝ)
      · exact aeval_homogeneousComponent_smul f d (k : ℝ) (x : ℝ) (y : ℝ)
    have hlow :
        (∑ i ∈ Finset.range d,
          (k : ℝ) ^ i * MvPolynomial.aeval ![(x : ℝ), (y : ℝ)]
            (MvPolynomial.homogeneousComponent i f)) ≤ (k : ℝ) ^ (d - 1) * B := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      have hpow : (k : ℝ) ^ i ≤ (k : ℝ) ^ (d - 1) := pow_le_pow_right₀ hk1 hi'
      have habs : MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent i f) ≤
          |MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent i f)| :=
        le_abs_self _
      calc
        (k : ℝ) ^ i * MvPolynomial.aeval ![(x : ℝ), (y : ℝ)]
            (MvPolynomial.homogeneousComponent i f)
            ≤ (k : ℝ) ^ i *
              |MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent i f)| := by
                gcongr
        _ ≤ (k : ℝ) ^ (d - 1) *
              |MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] (MvPolynomial.homogeneousComponent i f)| := by
                gcongr
    have hpow_split : (k : ℝ) ^ d * c = (k : ℝ) ^ (d - 1) * ((k : ℝ) * c) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hdpos]
    have hineq : 0 ≤ (k : ℝ) ^ (d - 1) * (B + (k : ℝ) * c) := by
      have hring : (k : ℝ) ^ (d - 1) * B + (k : ℝ) ^ (d - 1) * ((k : ℝ) * c) =
          (k : ℝ) ^ (d - 1) * (B + (k : ℝ) * c) := by ring
      linarith [hval_nonneg, hdecomp, hlow, hpow_split, hring]
    have hpow_pos : 0 < (k : ℝ) ^ (d - 1) := pow_pos (by linarith) _
    have hBc : 0 ≤ B + (k : ℝ) * c := (mul_nonneg_iff_of_pos_left hpow_pos).mp hineq
    have hk_mul : B + (-c) < (k : ℝ) * (-c) := by
      have hk' : B / (-c) + 1 < (k : ℝ) := hk
      have := mul_lt_mul_of_pos_right hk' hc_neg
      rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hc_neg), one_mul] at this
    linarith

lemma aeval_homogeneousComponent_totalDegree_nonneg {f : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ)) (u v : ℝ) :
    0 ≤ MvPolynomial.aeval ![u, v] (MvPolynomial.homogeneousComponent f.totalDegree f) := by
  have hclosed : IsClosed { p : ℝ × ℝ |
      0 ≤ MvPolynomial.aeval ![p.1, p.2] (MvPolynomial.homogeneousComponent f.totalDegree f) } :=
    isClosed_le continuous_const (continuous_aeval_pair _)
  refine Rat.denseRange_cast.induction_on₂ hclosed (fun q₀ q₁ => ?_) u v
  set L : ℕ := q₀.den * q₁.den
  have hL_pos : 0 < (L : ℝ) := by
    exact_mod_cast Nat.mul_pos q₀.pos q₁.pos
  have hq0 : (L : ℝ) * (q₀ : ℝ) = (((q₁.den : ℤ) * q₀.num : ℤ) : ℝ) := by
    have hrat : (L : ℚ) * q₀ = ((q₁.den : ℤ) * q₀.num : ℤ) := by
      calc
        (L : ℚ) * q₀ = (q₁.den : ℚ) * ((q₀.den : ℚ) * q₀) := by
          push_cast [L]
          ring
        _ = (q₁.den : ℚ) * (q₀.num : ℚ) := by rw [Rat.den_mul_eq_num]
        _ = (((q₁.den : ℤ) * q₀.num : ℤ) : ℚ) := by push_cast; rfl
    exact_mod_cast hrat
  have hq1 : (L : ℝ) * (q₁ : ℝ) = (((q₀.den : ℤ) * q₁.num : ℤ) : ℝ) := by
    have hrat : (L : ℚ) * q₁ = ((q₀.den : ℤ) * q₁.num : ℤ) := by
      calc
        (L : ℚ) * q₁ = (q₀.den : ℚ) * ((q₁.den : ℚ) * q₁) := by
          push_cast [L]
          ring
        _ = (q₀.den : ℚ) * (q₁.num : ℚ) := by rw [Rat.den_mul_eq_num]
        _ = (((q₀.den : ℤ) * q₁.num : ℤ) : ℚ) := by push_cast; rfl
    exact_mod_cast hrat
  have hint := aeval_homogeneousComponent_totalDegree_nonneg_int hf
    ((q₁.den : ℤ) * q₀.num) ((q₀.den : ℤ) * q₁.num)
  rw [← hq0, ← hq1, aeval_homogeneousComponent_smul] at hint
  exact (mul_nonneg_iff_of_pos_left (pow_pos hL_pos _)).mp hint

lemma even_totalDegree_of_nonneg_int_values {f : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ)) :
    Even f.totalDegree := by
  by_contra hnot_even
  have hodd : Odd f.totalDegree := Nat.not_even_iff_odd.mp hnot_even
  have hd1 : 1 ≤ f.totalDegree := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hne : MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero hd1
  have hex : ∃ w : Fin 2 → ℚ,
      MvPolynomial.eval w (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun w => by rw [hall w, map_zero])
  obtain ⟨w, hw⟩ := hex
  have hw_pair : ![w 0, w 1] = w := by
    ext i
    fin_cases i <;> rfl
  rw [← hw_pair] at hw
  have hreal_ne : MvPolynomial.aeval ![(w 0 : ℝ), (w 1 : ℝ)]
      (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0 := by
    rw [aeval_rat_eq_cast_eval]
    exact_mod_cast hw
  have hpos1 := aeval_homogeneousComponent_totalDegree_nonneg hf (w 0 : ℝ) (w 1 : ℝ)
  have hpos2 := aeval_homogeneousComponent_totalDegree_nonneg hf (-(w 0 : ℝ)) (-(w 1 : ℝ))
  have hneg_eval :
      MvPolynomial.aeval ![-(w 0 : ℝ), -(w 1 : ℝ)]
        (MvPolynomial.homogeneousComponent f.totalDegree f) =
      -MvPolynomial.aeval ![(w 0 : ℝ), (w 1 : ℝ)]
        (MvPolynomial.homogeneousComponent f.totalDegree f) := by
    have hsmul := aeval_homogeneousComponent_smul f f.totalDegree (-1 : ℝ) (w 0 : ℝ) (w 1 : ℝ)
    simpa [hodd.neg_one_pow] using hsmul
  rw [hneg_eval] at hpos2
  exact hreal_ne (by linarith)

lemma isBigO_of_totalDegree_eq_zero {f : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ))
    (hd0 : f.totalDegree = 0) :
    (fun n : ℕ => (OMA.S_mo_45511.valueCount f n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  have hcomp0 : MvPolynomial.homogeneousComponent 0 f = f := by
    have h := MvPolynomial.sum_homogeneousComponent (φ := f)
    simpa [hd0] using h
  have heval_const : ∀ x y : ℤ, OMA.S_mo_45511.evalAt f x y = OMA.S_mo_45511.evalAt f 0 0 := by
    intro x y
    have hsmul := eval₂_homogeneous_smul (RingHom.id ℚ) (MvPolynomial.homogeneousComponent 0 f)
      (MvPolynomial.homogeneousComponent_isHomogeneous 0 f) 0 (x : ℚ) (y : ℚ)
    simp only [zero_mul, pow_zero, one_mul] at hsmul
    rw [hcomp0, MvPolynomial.eval₂_id, MvPolynomial.eval₂_id] at hsmul
    simpa [OMA.S_mo_45511.evalAt] using hsmul.symm
  obtain ⟨m₀, hm₀⟩ := hf 0 0
  have hcard : ∀ n : ℕ, OMA.S_mo_45511.valueCount f n ≤ 1 := by
    intro n
    have hinj : Function.Injective
        (fun _ : { m : ℕ // m ≤ n ∧ ∃ x y : ℤ, OMA.S_mo_45511.evalAt f x y = (m : ℚ) } => ()) := by
      rintro ⟨a, _, x₁, y₁, ha⟩ ⟨b, _, x₂, y₂, hb⟩ _
      rw [heval_const x₁ y₁, hm₀] at ha
      rw [heval_const x₂ y₂, hm₀] at hb
      have ha' : a = m₀ := Nat.cast_injective ha.symm
      have hb' : b = m₀ := Nat.cast_injective hb.symm
      exact Subtype.ext (ha'.trans hb'.symm)
    simpa [OMA.S_mo_45511.valueCount] using Nat.card_le_card_of_injective _ hinj
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [Filter.eventually_atTop]
  refine ⟨3, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hn_pos.le, ?_⟩
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
    nlinarith
  have hone_le_div : 1 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    (one_le_div hsqrt_pos).mpr hsqrt_le
  have hvc_le : (OMA.S_mo_45511.valueCount f n : ℝ) ≤ 1 := by
    exact_mod_cast hcard n
  have hdiv_nonneg : 0 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := div_nonneg hn_pos.le hsqrt_pos.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hdiv_nonneg, one_mul]
  exact hvc_le.trans hone_le_div

/-- Coercive higher-degree polynomials (`4 ≤ f.totalDegree` whose leading homogeneous component
is strictly positive away from the origin in `ℝ²`) satisfy `valueCount f n = O(n / sqrt (log n))`. -/
def H1 : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℚ),
    (∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ)) →
    4 ≤ f.totalDegree →
    (∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
      0 < MvPolynomial.aeval ![u, v] (MvPolynomial.homogeneousComponent f.totalDegree f)) →
    (fun n : ℕ => (OMA.S_mo_45511.valueCount f n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))

/-- Quadratic polynomials (`f.totalDegree = 2`) whose integer values lie in `ℕ` satisfy
`valueCount f n = O(n / sqrt (log n))`. -/
def H2 : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℚ),
    (∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ)) →
    f.totalDegree = 2 →
    (fun n : ℕ => (OMA.S_mo_45511.valueCount f n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))

/-- Degenerate higher-degree polynomials (`4 ≤ f.totalDegree` whose leading homogeneous component
vanishes at some nonzero real vector) satisfy `valueCount f n = O(n / sqrt (log n))`. -/
def H3 : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℚ),
    (∀ x y : ℤ, ∃ m : ℕ, OMA.S_mo_45511.evalAt f x y = (m : ℚ)) →
    4 ≤ f.totalDegree →
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
      MvPolynomial.aeval ![u, v] (MvPolynomial.homogeneousComponent f.totalDegree f) = 0) →
    (fun n : ℕ => (OMA.S_mo_45511.valueCount f n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_45511.main := by
  intro h1 h2 h3 f hf
  rcases le_or_gt 4 f.totalDegree with hd4 | hdlt4
  · by_cases hpos : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
        0 < MvPolynomial.aeval ![u, v] (MvPolynomial.homogeneousComponent f.totalDegree f)
    · exact h1 f hf hd4 hpos
    · push Not at hpos
      obtain ⟨u, v, huv, hle⟩ := hpos
      have hge := aeval_homogeneousComponent_totalDegree_nonneg hf u v
      exact h3 f hf hd4 ⟨u, v, huv, le_antisymm hle hge⟩
  · rcases even_totalDegree_of_nonneg_int_values hf with ⟨k, hk⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · exact isBigO_of_totalDegree_eq_zero hf (by omega)
    · exact h2 f hf (by omega)

end OMA.R_mo_45511_R1
