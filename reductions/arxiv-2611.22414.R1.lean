import OMAStatements.S_arxiv_2611_22414

-- Reduction arxiv-2611.22414.R1 of Small-ball asymptotics of Gaussian matrix products: Open Fermi shells and the Grassmannian
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2611_22414_R1

open OMA.S_arxiv_2611_22414
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

private theorem measurable_prefix {N : ℕ} {d : Fin (N + 1) → ℕ}
    (k : ℕ) (hk : k ≤ N) (i : Fin (d ⟨k, Nat.lt_succ_of_le hk⟩))
    (l : Fin (d 0)) :
    Measurable (fun x : MatrixEntry d → ℝ => prefixProduct x k hk i l) := by
  induction k with
  | zero =>
    exact measurable_const
  | succ k ih =>
    simp only [prefixProduct]
    refine Finset.measurable_sum _ fun u _ => ?_
    exact (measurable_pi_apply _).mul (ih _ u)

private theorem measurable_frobenius {N : ℕ} (d : Fin (N + 1) → ℕ) :
    Measurable (squaredFrobenius (d := d)) := by
  unfold squaredFrobenius
  exact Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (measurable_prefix N le_rfl i j).pow_const _

private theorem positive_cost {N : ℕ} {n : ℕ} (hn : 0 < n) (ν e : Fin N → ℕ) :
    0 < occupationCost n ν e := by
  have h := Nat.mul_le_mul (show 1 ≤ n by omega) (show 2 ≤ n + 1 by omega)
  have hbase : 2 ≤ n * (n + 1) := by simpa using h
  unfold occupationCost
  omega

private theorem one_factor_squaredFrobenius (d : Fin 2 → ℕ) (x : MatrixEntry d → ℝ) :
    squaredFrobenius x = ∑ k : MatrixEntry d, x k ^ 2 := by
  have h (i : Fin (d 1)) (k : Fin (d 0)) :
      prefixProduct x 1 le_rfl i k = x ⟨0, (i, k)⟩ := by
    change (∑ z : Fin (d 0), x ⟨0, (i, z)⟩ * (if z.val = k.val then 1 else 0)) = _
    simp [mul_ite, Fin.val_inj]
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
  unfold squaredFrobenius
  simp_rw [h]
  rfl

private theorem one_factor_constant (d : Fin 2 → ℕ) (m : Fin 2)
    (hd : ∀ i, 0 < d i) (hm : ∀ i, d m ≤ d i)
    (e : Fin 1 → ℕ) (he : ∑ j, e j = d m)
    (L : ℕ)
    (hL₁ : levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) L < d m)
    (hL₂ : d m ≤ levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) (L + 1)) :
    let n := d m
    let ν : Fin 1 → ℕ := fun j ↦ d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    C = d 0 * d 1 ∧ q = 0 ∧
      shellVolume μ h * realParticleConstant n C ν e =
        (2 : ℝ) ^ (-(d 0 * d 1 : ℕ) / 2 : ℝ) /
          Real.Gamma ((d 0 * d 1 : ℕ) / 2 + 1 : ℝ) := by
  classical
  let n := d m
  let ν : Fin 1 → ℕ := fun j ↦ d (m.succAbove j) - n
  let C := occupationCost n ν e
  let μ := shellSize ν L
  let h := n - levelsBelow ν L
  have hnp : 0 < n := hd m
  have he0 : e 0 = n := by simpa only [Fin.sum_univ_one] using he
  have hC₀ : C = n * (n + ν 0) := by
    dsimp [C, occupationCost]
    rw [Fin.sum_univ_one, he0, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_range_id]
    have hn : n * (n + 1) = n * (n - 1) + 2 * n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnp.ne'
      rw [hk, Nat.succ_sub_one]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hn, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hdvd : 2 ∣ n * (n - 1) := Nat.two_dvd_mul_sub_one n
    have hdiv := Nat.div_mul_cancel hdvd
    have hh : n * (n - 1) + n = n * n := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hsum : n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by omega
    calc
      _ = (n * (n - 1) / 2 + n * (n - 1) / 2) + n + n * ν 0 := by
        change n * (n - 1) / 2 + n + (n * ν 0 + n * (n - 1) / 2) = _
        ac_rfl
      _ = n * n + n * ν 0 := by rw [hsum, hh]
      _ = _ := by rw [Nat.mul_add]
  have hC : C = d 0 * d 1 := by
    rw [hC₀]
    have hν : n + ν 0 = d (m.succAbove 0) := Nat.add_sub_of_le (hm _)
    rw [hν]
    fin_cases m
    · rfl
    · exact Nat.mul_comm _ _
  have hl₁ : L - ν 0 < n := by simpa [levelsBelow, ν, n, Fin.sum_univ_one] using hL₁
  have hl₂ : n ≤ L + 1 - ν 0 := by simpa [levelsBelow, ν, n, Fin.sum_univ_one] using hL₂
  have hνL : ν 0 ≤ L := by omega
  have hμ : μ = 1 := by
    simp [μ, shellSize, Subsingleton.eq_zero (α := Fin 1), hνL]
  have hh : h = 1 := by
    change n - levelsBelow ν L = 1
    rw [levelsBelow, Fin.sum_univ_one]
    omega
  change C = _ ∧ h * (μ - h) = 0 ∧
    shellVolume μ h * realParticleConstant n C ν e = _
  refine ⟨hC, by simp [hh, hμ], ?_⟩
  have hGamma : gammaSuperfactorial n ≠ 0 := by
    unfold gammaSuperfactorial
    refine Finset.prod_ne_zero_iff.2 fun t ht ↦ (Real.Gamma_pos_of_pos ?_).ne'
    have ht' : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    positivity
  rw [hh, hμ, hC]
  simp [shellVolume, realParticleConstant, he0, hGamma]

private theorem scalar_gaussian_laplace (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : ℝ, Real.exp (-t * x ^ 2) ∂gaussianReal 0 1) =
      Real.sqrt (2 * t + 1)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (-t * x ^ 2)) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2) := by
    funext x
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have ht' : t + 1 / 2 ≠ 0 := by positivity
  have ht'' : 2 * t + 1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, ht', ht'']

private theorem one_factor_laplace (d : Fin 2 → ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
      ∂(Measure.pi (fun _ : MatrixEntry d => gaussianReal 0 1))) =
      Real.sqrt (2 * t + 1)⁻¹ ^ (d 0 * d 1) := by
  have hExp : (fun x ↦ Real.exp (-t * squaredFrobenius (d := d) x)) =
      fun x ↦ ∏ k : MatrixEntry d, Real.exp (-t * x k ^ 2) := by
    funext x
    rw [one_factor_squaredFrobenius, ← Real.exp_sum, Finset.mul_sum]
  rw [hExp, integral_fintype_prod_eq_pow (ι := MatrixEntry d) (μ := gaussianReal 0 1)
    (fun x : ℝ ↦ Real.exp (-t * x ^ 2)), scalar_gaussian_laplace t ht]
  have hcard : Fintype.card (MatrixEntry d) = d 0 * d 1 := by
    simp [Fintype.card_sigma, Nat.mul_comm]
  rw [hcard]

private theorem one_factor_laplace_limit (d : Fin 2 → ℕ) :
    let α : ℝ := (d 0 * d 1 : ℕ) / 2
    Tendsto (fun t : ℝ ↦ t ^ α * ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
      ∂(Measure.pi (fun _ : MatrixEntry d => gaussianReal 0 1)))
      atTop (𝓝 ((2 : ℝ) ^ (-α))) := by
  let α : ℝ := (d 0 * d 1 : ℕ) / 2
  change Tendsto _ atTop (𝓝 ((2 : ℝ) ^ (-α)))
  have hbase : Tendsto (fun t : ℝ ↦ 2 + t⁻¹) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_inv_atTop_zero
  apply (hbase.rpow_const (p := -α) (Or.inl (by norm_num))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [one_factor_laplace d t ht.le]
  have heq : 2 + t⁻¹ = (2 * t + 1) / t := by field_simp
  rw [heq, Real.div_rpow (by linarith : 0 ≤ 2 * t + 1) ht.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_neg_eq_inv_rpow]
  have ha : -((1 / 2 : ℝ) * (↑(d 0 * d 1) : ℝ)) = -α := by dsimp [α]; ring
  rw [ha, Real.rpow_neg ht.le]
  field_simp [show t ^ α ≠ 0 by positivity]
  rfl

private theorem one_factor_normalized_laplace (d : Fin 2 → ℕ) (m : Fin 2)
    (hd : ∀ i, 0 < d i) (hm : ∀ i, d m ≤ d i)
    (e : Fin 1 → ℕ) (he : ∑ j, e j = d m)
    (L : ℕ)
    (hL₁ : levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) L < d m)
    (hL₂ : d m ≤ levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) (L + 1)) :
    let n := d m
    let ν : Fin 1 → ℕ := fun j ↦ d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    let α : ℝ := (C : ℝ) / 2
    Tendsto (fun t : ℝ ↦ t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
        ∂(Measure.pi (fun _ : MatrixEntry d => gaussianReal 0 1)))
      atTop (𝓝 (Real.Gamma (α + 1) * (shellVolume μ h * realParticleConstant n C ν e))) := by
  dsimp only
  obtain ⟨hC, hq, hconst⟩ := one_factor_constant d m hd hm e he L hL₁ hL₂
  rw [hconst, hC, hq]
  have hGamma : Real.Gamma ((d 0 * d 1 : ℕ) / 2 + 1 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp only [pow_zero, div_one]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hGamma]
  simpa only [neg_div] using one_factor_laplace_limit d

/-- The Laplace coefficients for shells with at most one logarithm and for
vector chains. These are the closed forms in Tian's Theorems C and D. -/
def H1 : Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N) (d : Fin (N + 1) → ℕ)
    (_hd : ∀ i, 0 < d i) (m : Fin (N + 1)) (_hm : ∀ i, d m ≤ d i)
    (e : Fin N → ℕ) (_he : ∑ j, e j = d m)
    (_he_min : ∀ e' : Fin N → ℕ, (∑ j, e' j = d m) →
      occupationCost (d m) (fun j => d (m.succAbove j) - d m) e ≤
        occupationCost (d m) (fun j => d (m.succAbove j) - d m) e')
    (L : ℕ) (_hL₁ : levelsBelow (fun j => d (m.succAbove j) - d m) L < d m)
    (_hL₂ : d m ≤ levelsBelow (fun j => d (m.succAbove j) - d m) (L + 1)),
    let n := d m
    let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    let α : ℝ := (C : ℝ) / 2
    (q ≤ 1 ∨ n = 1) →
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
        ∂(Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)))
      atTop (𝓝 (Real.Gamma (α + 1) * (shellVolume μ h * realParticleConstant n C ν e)))

/-- The Laplace coefficient for the remaining real Gaussian matrix products.
A logarithmic change of variables in the Bartlett integral treats the square
width-two family, including shells with arbitrarily many logarithms. -/
def H2 : Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N) (d : Fin (N + 1) → ℕ)
    (_hd : ∀ i, 0 < d i) (m : Fin (N + 1)) (_hm : ∀ i, d m ≤ d i)
    (e : Fin N → ℕ) (_he : ∑ j, e j = d m)
    (_he_min : ∀ e' : Fin N → ℕ, (∑ j, e' j = d m) →
      occupationCost (d m) (fun j => d (m.succAbove j) - d m) e ≤
        occupationCost (d m) (fun j => d (m.succAbove j) - d m) e')
    (L : ℕ) (_hL₁ : levelsBelow (fun j => d (m.succAbove j) - d m) L < d m)
    (_hL₂ : d m ≤ levelsBelow (fun j => d (m.succAbove j) - d m) (L + 1)),
    let n := d m
    let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    let α : ℝ := (C : ℝ) / 2
    (1 < q ∧ 1 < n) →
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
        ∂(Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)))
      atTop (𝓝 (Real.Gamma (α + 1) * (shellVolume μ h * realParticleConstant n C ν e)))

/-- Karamata–Feller at the origin for a probability distribution, specialized
to a power and a nonnegative integer logarithmic exponent. For a zero limit,
the elementary bound on the interval CDF by `exp 1` times its Laplace transform
at the reciprocal endpoint suffices. See Feller, Vol. II, XIII.5, Theorem 3. -/
def H3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (X : Ω → ℝ), Measurable X → (∀ x, 0 ≤ X x) →
    ∀ (α : ℝ), 0 < α → ∀ (q : ℕ) (K : ℝ),
      Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
        ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 (Real.Gamma (α + 1) * K)) →
      Tendsto (fun ε : ℝ =>
        P.real {x | X x ≤ ε} / (ε ^ α * (Real.log (1 / ε)) ^ q))
        (𝓝[>] 0) (𝓝 K)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_22414.main := by
  intro hknown hremaining htaub N hN d hd m hm e he hem L hL₁ hL₂
  dsimp only
  let n := d m
  let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
  let C := occupationCost n ν e
  let μ := shellSize ν L
  let h := n - levelsBelow ν L
  let q := h * (μ - h)
  let α : ℝ := (C : ℝ) / 2
  let K := shellVolume μ h * realParticleConstant n C ν e
  let P := Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)
  have hα : 0 < α := by
    have hpos : (0 : ℝ) < C := by exact_mod_cast positive_cost (hd m) ν e
    exact div_pos hpos (by norm_num)
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hnonneg (x : MatrixEntry d → ℝ) : 0 ≤ squaredFrobenius x := by
    unfold squaredFrobenius
    positivity
  have hLap : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * squaredFrobenius (d := d) x) ∂P) atTop
      (𝓝 (Real.Gamma (α + 1) * K)) := by
    by_cases hone : N = 1
    · subst N
      exact one_factor_normalized_laplace d m hd hm e he L hL₁ hL₂
    · by_cases hcase : q ≤ 1 ∨ n = 1
      · exact hknown N (by omega) d hd m hm e he hem L hL₁ hL₂ hcase
      · have hpos : 0 < n := hd m
        have hopen : 1 < q ∧ 1 < n := by omega
        exact hremaining N (by omega) d hd m hm e he hem L hL₁ hL₂ hopen
  exact htaub _ P hP (squaredFrobenius (d := d)) (measurable_frobenius d) hnonneg
    α hα q K hLap

end OMA.R_arxiv_2611_22414_R1
