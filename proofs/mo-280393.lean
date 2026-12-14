import OMAStatements.S_mo_280393

-- Proof of MathOverflow 280393: Pisier's property (α) for L^p spaces (1 ≤ p < ∞)
-- Reduces Bernoulli expectations on Ω × Ω to finite uniform sums over (Fin n → Bool)^2:
-- * 1 ≤ p ≤ 2: upper bound (C = 1) via Minkowski in PiLp(2/p); lower bound via 4th-moment Hölder.
-- * 2 ≤ p < ∞: lower bound (c = 1) via triangle inequality in L^{p/2}(μ); upper bound via
--   iterated 1D Khintchine (Rademacher subgaussian MGF + L^{p/2} triangle inequality).

namespace OMA.P280393

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
open Real Fintype

lemma d12 (x : ℝ) : cosh x ≤ exp (x ^ 2 / 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → cosh y ≤ exp (y ^ 2 / 2) := by
    intro y hy
    have hsinh : ∀ t : ℝ, 0 ≤ t → sinh t ≤ t * cosh t := by
      intro t ht
      let g : ℝ → ℝ := fun z => z * cosh z - sinh z
      have hg_mono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        · exact ((differentiable_id.mul Real.differentiable_cosh).sub
            Real.differentiable_sinh).differentiableOn
        · intro z hz
          have hd : HasDerivAt g (z * sinh z) z := by
            have h1 := (hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)
            exact (h1.sub (Real.hasDerivAt_sinh z)).congr_deriv (by ring)
          rw [hd.deriv]
          exact mul_nonneg (le_of_lt (by simpa using hz)) (Real.sinh_nonneg_iff.2 (le_of_lt (by simpa using hz)))
      have hg0 : g 0 ≤ g t := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      have hg0_eq : g 0 = 0 := by simp [g]
      linarith [hg0, hg0_eq]
    let h : ℝ → ℝ := fun z => exp (-z ^ 2 / 2) * cosh z
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact (((Real.continuous_exp.comp (by fun_prop)).mul Real.continuous_cosh)).continuousOn
      · exact (((Real.differentiable_exp.comp (by fun_prop)).mul
          Real.differentiable_cosh)).differentiableOn
      · intro z hz
        have hlin : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-z) z :=
          (((hasDerivAt_pow 2 z).neg).div_const 2).congr_deriv (by ring)
        have hd : HasDerivAt h (exp (-z ^ 2 / 2) * (sinh z - z * cosh z)) z :=
          (hlin.exp.mul (Real.hasDerivAt_cosh z)).congr_deriv (by ring)
        rw [hd.deriv]
        have hz0 : 0 ≤ z := le_of_lt (by simpa using hz)
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.2 (hsinh z hz0))
    have hle1 : h y ≤ h 0 := hh_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
    have h0 : h 0 = 1 := by simp [h]
    rw [h0] at hle1
    have hexp_pos : 0 < exp (y ^ 2 / 2) := exp_pos _
    calc
      cosh y = exp (y ^ 2 / 2) * (exp (-y ^ 2 / 2) * cosh y) := by
        rw [← mul_assoc, ← Real.exp_add, show y ^ 2 / 2 + -y ^ 2 / 2 = 0 by ring,
          Real.exp_zero, one_mul]
      _ ≤ exp (y ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle1 hexp_pos.le
      _ = exp (y ^ 2 / 2) := mul_one _
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa [Real.cosh_neg, neg_sq] using hnonneg (-x) (neg_nonneg.2 hx)

def sgn (b : Bool) : ℝ := if b then 1 else -1

def d14 {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : ℝ := sgn (σ i)

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

lemma d15 (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

lemma d7 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (ε : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i)) (hindep : iIndepFun ε P)
    (hval : ∀ i ω, ε i ω = 1 ∨ ε i ω = -1)
    (hprob : ∀ i, P {ω | ε i ω = 1} = 1 / 2 ∧ P {ω | ε i ω = -1} = 1 / 2)
    (G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ∫ q : Ω × Ω, G (fun i => ε i q.1) (fun j => ε j q.2) ∂(P.prod P) =
      ((2 : ℝ) ^ (2 * n))⁻¹ *
        ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool, G (d14 σ) (d14 τ) := by
  let A : (Fin n → Bool) → Set Ω := fun σ => ⋂ i : Fin n, {ω | ε i ω = sgn (σ i)}
  have hA_meas : ∀ σ, MeasurableSet (A σ) := fun σ =>
    MeasurableSet.iInter fun i => hmeas i (measurableSet_singleton _)
  have hA_disj : Pairwise fun σ τ => Disjoint (A σ) (A τ) := by
    intro σ τ hne
    rw [Set.disjoint_left]
    intro ω hσ hτ
    apply hne
    ext i
    have h1 := (Set.mem_iInter.1 hσ i)
    have h2 := (Set.mem_iInter.1 hτ i)
    change ε i ω = sgn (σ i) at h1
    change ε i ω = sgn (τ i) at h2
    have h12 : sgn (σ i) = sgn (τ i) := h1.symm.trans h2
    cases hsi : σ i <;> cases hti : τ i <;> simp [hsi, hti, sgn] at h12 ⊢ <;> norm_num at h12
  have hA_cover : ∀ ω, ∃ σ, ω ∈ A σ := by
    intro ω
    refine ⟨fun i => decide (ε i ω = 1), Set.mem_iInter.2 fun i => ?_⟩
    change ε i ω = sgn (decide (ε i ω = 1))
    rcases hval i ω with h | h <;> simp [h, sgn]
  have hA_prob : ∀ σ, P (A σ) = (1 / 2 : ℝ≥0∞) ^ n := by
    intro σ
    have hm : ∀ i : Fin n,
        MeasurableSet[MeasurableSpace.comap (ε i) inferInstance] {ω | ε i ω = sgn (σ i)} :=
      fun i => ⟨{sgn (σ i)}, measurableSet_singleton _, rfl⟩
    rw [hindep.meas_iInter hm]
    have heach : ∀ i : Fin n, P {ω | ε i ω = sgn (σ i)} = 1 / 2 := fun i => by
      cases hsi : σ i
      · simpa [sgn, hsi] using (hprob i).2
      · simpa [sgn, hsi] using (hprob i).1
    simp [heach]
  let B : (Fin n → Bool) × (Fin n → Bool) → Set (Ω × Ω) := fun k => A k.1 ×ˢ A k.2
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k => (hA_meas k.1).prod (hA_meas k.2)
  have hB_disj : Pairwise fun k₁ k₂ => Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro q h1 h2
    apply hne
    ext1
    · by_contra hne1
      exact (Set.disjoint_left.1 (hA_disj hne1)) h1.1 h2.1
    · by_contra hne2
      exact (Set.disjoint_left.1 (hA_disj hne2)) h1.2 h2.2
  have hB_prob : ∀ k, (P.prod P) (B k) = (1 / 2 : ℝ≥0∞) ^ (2 * n) := by
    intro k
    rw [Measure.prod_prod, hA_prob k.1, hA_prob k.2, ← pow_add, two_mul]
  have hfun : (fun q : Ω × Ω => G (fun i => ε i q.1) (fun j => ε j q.2)) =
      fun q => ∑ k : (Fin n → Bool) × (Fin n → Bool),
        (B k).indicator (fun _ => G (d14 k.1) (d14 k.2)) q := by
    ext q
    obtain ⟨σ, hσ⟩ := hA_cover q.1
    obtain ⟨τ, hτ⟩ := hA_cover q.2
    have hq : q ∈ B (σ, τ) := ⟨hσ, hτ⟩
    have hsum : ∑ k : (Fin n → Bool) × (Fin n → Bool),
        (B k).indicator (fun _ => G (d14 k.1) (d14 k.2)) q = G (d14 σ) (d14 τ) := by
      rw [Finset.sum_eq_single (σ, τ)]
      · simp [Set.indicator_of_mem hq]
      · intro k _ hk
        have hnot : q ∉ B k := fun hk' => Set.disjoint_left.1 (hB_disj hk.symm) hq hk'
        simp [Set.indicator_of_notMem hnot]
      · intro hmem; exact absurd (mem_univ _) hmem
    rw [hsum]
    have h1 : (fun i => ε i q.1) = d14 σ := by
      ext i; exact Set.mem_iInter.1 hσ i
    have h2 : (fun j => ε j q.2) = d14 τ := by
      ext j; exact Set.mem_iInter.1 hτ j
    rw [h1, h2]
  have o : ∀ k ∈ (univ : Finset ((Fin n → Bool) × (Fin n → Bool))),
      Integrable ((B k).indicator (fun _ => G (d14 k.1) (d14 k.2))) (P.prod P) := by
    intro k _
    rw [integrable_indicator_iff (hB_meas k)]
    exact integrableOn_const (hs := measure_ne_top _ _)
  rw [hfun, integral_finsetSum _ o]
  simp_rw [integral_indicator (hB_meas _), setIntegral_const, smul_eq_mul,
    Measure.real_def, hB_prob]
  have htoReal : ((1 / 2 : ℝ≥0∞) ^ (2 * n)).toReal = ((2 : ℝ) ^ (2 * n))⁻¹ := by
    rw [ENNReal.toReal_pow, show (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ from one_div 2,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  simp_rw [htoReal, ← mul_sum]
  rw [sum_prod_type]

lemma d16 (n : ℕ) (i j : Fin n) :
    ∑ σ : Fin n → Bool, sgn (σ i) * sgn (σ j) = if i = j then (2 : ℝ) ^ n else 0 := by
  split_ifs with hij
  · subst hij
    simp_rw [d15]
    simp [card_bool]
  · let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun σ => Function.update σ i (!(σ i))
        invFun := fun σ => Function.update σ i (!(σ i))
        left_inv := fun σ => by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun σ => by ext k; by_cases hk : k = i <;> simp [hk] }
    have hneg : ∑ σ : Fin n → Bool, sgn (σ i) * sgn (σ j) =
        -(∑ σ : Fin n → Bool, sgn (σ i) * sgn (σ j)) := by
      conv_lhs => rw [← Fintype.sum_equiv e _ (fun σ => sgn (σ i) * sgn (σ j)) (fun _ => rfl)]
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun σ _ => ?_
      have h1 : sgn ((e σ) i) = -sgn (σ i) := by
        cases hsi : σ i <;> simp [e, hsi, sgn]
      have h2 : sgn ((e σ) j) = sgn (σ j) := by
        simp [e, Ne.symm hij]
      rw [h1, h2]
      ring
    linarith

lemma d8 (n : ℕ) (a : Fin n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * a i) ^ 2 =
      ∑ i : Fin n, a i ^ 2 := by
  have hexp : ∀ σ : Fin n → Bool,
      (∑ i : Fin n, sgn (σ i) * a i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (sgn (σ i) * sgn (σ j)) := fun σ => by
    rw [sq, Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  have hswap : (∑ σ : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (sgn (σ i) * sgn (σ j))) =
      ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * ∑ σ : Fin n → Bool, sgn (σ i) * sgn (σ j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
  rw [hswap]
  simp only [d16, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
    ← Finset.sum_mul, ← sq]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h2n]

lemma d17 (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, exp (t * ∑ i : Fin n, sgn (σ i) * a i) ≤
      exp (t ^ 2 * (∑ i : Fin n, a i ^ 2) / 2) := by
  have hprod : ∑ σ : Fin n → Bool, exp (t * ∑ i : Fin n, sgn (σ i) * a i) =
      ∏ i : Fin n, (exp (t * a i) + exp (-(t * a i))) := by
    have h1 : ∀ σ : Fin n → Bool,
        exp (t * ∑ i : Fin n, sgn (σ i) * a i) = ∏ i : Fin n, exp (t * (sgn (σ i) * a i)) := by
      intro σ
      rw [mul_sum, Real.exp_sum]
    simp_rw [h1]
    have h2 : (∏ i : Fin n, (exp (t * a i) + exp (-(t * a i)))) =
        ∏ i : Fin n, ∑ b : Bool, exp (t * (sgn b * a i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp [sgn]
    rw [h2, Fintype.prod_sum]
  rw [hprod]
  have hpow : ((2 : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (1 / 2 : ℝ) := by
    simp [Finset.prod_const]
  rw [hpow, ← Finset.prod_mul_distrib]
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      (1 / 2 : ℝ) * (exp (t * a i) + exp (-(t * a i))) ≤
        exp (t ^ 2 * a i ^ 2 / 2) := fun i _ => by
    have hcosh : (1 / 2 : ℝ) * (exp (t * a i) + exp (-(t * a i))) = cosh (t * a i) := by
      rw [Real.cosh_eq]; ring
    rw [hcosh]
    simpa [mul_pow] using d12 (t * a i)
  calc
    ∏ i : Fin n, (1 / 2 : ℝ) * (exp (t * a i) + exp (-(t * a i)))
      ≤ ∏ i : Fin n, exp (t ^ 2 * a i ^ 2 / 2) :=
          Finset.prod_le_prod (fun i _ => by positivity) hterm
    _ = exp (∑ i : Fin n, (t ^ 2 * a i ^ 2 / 2)) := (Real.exp_sum _ _).symm
    _ = exp (t ^ 2 * (∑ i : Fin n, a i ^ 2) / 2) := by
          congr 1
          rw [← Finset.sum_div, ← mul_sum]

lemma d1 (n : ℕ) (a : Fin n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * a i) ^ 4 ≤
      48 * exp (1 / 2) * (∑ i : Fin n, a i ^ 2) ^ 2 := by
  set S2 : ℝ := ∑ i : Fin n, a i ^ 2
  by_cases hS2 : S2 = 0
  · have ha0 : ∀ i : Fin n, a i = 0 := by
      intro i
      have hle : a i ^ 2 ≤ S2 := single_le_sum (fun j _ => sq_nonneg (a j)) (mem_univ i)
      rw [hS2] at hle
      nlinarith [sq_nonneg (a i)]
    simp [ha0, hS2]
  have hS2_pos : 0 < S2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (a i)) (Ne.symm hS2)
  let t : ℝ := (sqrt S2)⁻¹
  have ht_pos : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hS2_pos)
  have ht2 : t ^ 2 * S2 = 1 := by
    simp only [t, inv_pow, sq_sqrt hS2_pos.le]
    field_simp [hS2_pos.ne']
  have hmgf_pos := d17 n a t
  have hmgf_neg := d17 n a (-t)
  rw [neg_sq, ht2] at hmgf_neg
  rw [ht2] at hmgf_pos
  have hpt : ∀ u : ℝ, u ^ 4 ≤ 24 * (exp u + exp (-u)) := fun u => by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have h4 : |u| ^ 4 / 24 ≤ exp |u| := by
      have h0 : 0 ≤ (1 : ℝ) + |u| + |u| ^ 2 / 2 + |u| ^ 3 / ↑(Nat.factorial 3) := by positivity
      have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac4] at hsum
      linarith
    have hu4 : u ^ 4 = |u| ^ 4 := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; ring
    have hexp : exp |u| ≤ exp u + exp (-u) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [exp_pos (-u)]
      · rw [abs_of_nonpos hu]; linarith [exp_pos u]
    linarith
  have hsum4 : ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (t * ∑ i : Fin n, sgn (σ i) * a i) ^ 4 ≤
      48 * exp (1 / 2) := by
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (t * ∑ i : Fin n, sgn (σ i) * a i) ^ 4
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            24 * (exp (t * ∑ i : Fin n, sgn (σ i) * a i) +
              exp (-t * ∑ i : Fin n, sgn (σ i) * a i)) := by
            gcongr with σ _
            simpa [neg_mul] using hpt (t * ∑ i : Fin n, sgn (σ i) * a i)
      _ = 24 * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, exp (t * ∑ i : Fin n, sgn (σ i) * a i) +
            ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, exp (-t * ∑ i : Fin n, sgn (σ i) * a i)) := by
            rw [← mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ 24 * (exp (1 / 2) + exp (1 / 2)) := by
            gcongr
      _ = 48 * exp (1 / 2) := by ring
  have hscale : (t ^ 4) * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * a i) ^ 4) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (t * ∑ i : Fin n, sgn (σ i) * a i) ^ 4 := by
    simp_rw [mul_pow, ← mul_sum]; ring
  rw [← hscale] at hsum4
  have ht4 : t ^ 4 = (S2 ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    have hmul : (t ^ 2) ^ 2 * S2 ^ 2 = 1 := by rw [← mul_pow, ht2, one_pow]
    exact eq_inv_of_mul_eq_one_left hmul
  rw [ht4] at hsum4
  calc
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * a i) ^ 4
      = S2 ^ 2 * ((S2 ^ 2)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * a i) ^ 4)) := by
          field_simp [hS2_pos.ne']
    _ ≤ S2 ^ 2 * (48 * exp (1 / 2)) := mul_le_mul_of_nonneg_left hsum4 (sq_nonneg S2)
    _ = 48 * exp (1 / 2) * S2 ^ 2 := by ring

lemma d19 (n : ℕ) (a : Fin n → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |∑ i : Fin n, sgn (σ i) * a i| ^ p ≤
      (2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) + 1) * (∑ i : Fin n, a i ^ 2) ^ (p / 2) := by
  set S2 : ℝ := ∑ i : Fin n, a i ^ 2
  have hp0 : 0 < p := by linarith
  by_cases hS2 : S2 = 0
  · have ha0 : ∀ i : Fin n, a i = 0 := fun i => by
      have hle : a i ^ 2 ≤ S2 := single_le_sum (fun j _ => sq_nonneg (a j)) (mem_univ i)
      rw [hS2] at hle
      nlinarith [sq_nonneg (a i)]
    simp [ha0, hS2, zero_rpow hp0.ne', zero_rpow (by positivity : p / 2 ≠ 0)]
  have hS2_pos : 0 < S2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (a i)) (Ne.symm hS2)
  let t : ℝ := (sqrt S2)⁻¹
  have ht_pos : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hS2_pos)
  have ht2 : t ^ 2 * S2 = 1 := by
    simp only [t, inv_pow, sq_sqrt hS2_pos.le]
    field_simp [hS2_pos.ne']
  have hmgf_pos := d17 n a t
  have hmgf_neg := d17 n a (-t)
  rw [neg_sq, ht2] at hmgf_neg
  rw [ht2] at hmgf_pos
  set m : ℕ := Nat.ceil p
  have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hpt : ∀ u : ℝ, |u| ^ p ≤ (m.factorial : ℝ) * (exp u + exp (-u)) + 1 := fun u => by
    have hpow : |u| ^ p ≤ |u| ^ m + 1 := by
      rcases le_or_gt |u| 1 with hu | hu
      · have h1 : |u| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg u) hu hp0.le
        linarith [pow_nonneg (abs_nonneg u) m]
      · have h1 : |u| ^ p ≤ |u| ^ (m : ℝ) := rpow_le_rpow_of_exponent_le hu.le hpm
        rw [rpow_natCast] at h1
        linarith
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) (m + 1)
    have hsingle : |u| ^ m / (m.factorial : ℝ) ≤ exp |u| := by
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
      have hle : |u| ^ m / (m.factorial : ℝ) ≤
          ∑ j ∈ Finset.range (m + 1), |u| ^ j / (j.factorial : ℝ) :=
        single_le_sum (fun j _ => div_nonneg (pow_nonneg (abs_nonneg u) j)
          (Nat.cast_nonneg _)) hmem
      exact hle.trans hsum
    have hfac : |u| ^ m ≤ (m.factorial : ℝ) * exp |u| := by
      have hmpos : (0 : ℝ) < m.factorial := by positivity
      rwa [div_le_iff₀ hmpos, mul_comm] at hsingle
    have hexp : exp |u| ≤ exp u + exp (-u) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [exp_pos (-u)]
      · rw [abs_of_nonpos hu]; linarith [exp_pos u]
    have hfacpos : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
    nlinarith
  have hsum_p : ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |t * ∑ i : Fin n, sgn (σ i) * a i| ^ p ≤
      2 * (m.factorial : ℝ) * exp (1 / 2) + 1 := by
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |t * ∑ i : Fin n, sgn (σ i) * a i| ^ p
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            ((m.factorial : ℝ) * (exp (t * ∑ i : Fin n, sgn (σ i) * a i) +
              exp (-t * ∑ i : Fin n, sgn (σ i) * a i)) + 1) := by
            gcongr with σ _
            simpa [neg_mul] using hpt (t * ∑ i : Fin n, sgn (σ i) * a i)
      _ = (m.factorial : ℝ) * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
              exp (t * ∑ i : Fin n, sgn (σ i) * a i) +
            ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
              exp (-t * ∑ i : Fin n, sgn (σ i) * a i)) +
            ((2 : ℝ) ^ n)⁻¹ * ∑ _σ : Fin n → Bool, (1 : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_sum]; ring
      _ ≤ (m.factorial : ℝ) * (exp (1 / 2) + exp (1 / 2)) + 1 := by
            have hcard : ((2 : ℝ) ^ n)⁻¹ * ∑ _σ : Fin n → Bool, (1 : ℝ) = 1 := by
              simp [card_bool]
            rw [hcard]
            gcongr
      _ = 2 * (m.factorial : ℝ) * exp (1 / 2) + 1 := by ring
  have hscale : t ^ p * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |∑ i : Fin n, sgn (σ i) * a i| ^ p) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |t * ∑ i : Fin n, sgn (σ i) * a i| ^ p := by
    simp_rw [abs_mul, abs_of_pos ht_pos, mul_rpow ht_pos.le (abs_nonneg _), ← mul_sum]
    ring
  rw [← hscale] at hsum_p
  have htp_inv : (t ^ p)⁻¹ = S2 ^ (p / 2) := by
    rw [show t ^ p = (S2 ^ (p / 2))⁻¹ from by
      rw [show t = (S2 ^ (1 / 2 : ℝ))⁻¹ from by simp [t, sqrt_eq_rpow],
        Real.inv_rpow (rpow_nonneg hS2_pos.le _), ← rpow_mul hS2_pos.le]
      congr 2; ring, inv_inv]
  calc
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |∑ i : Fin n, sgn (σ i) * a i| ^ p
      = (t ^ p)⁻¹ * (t ^ p * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, |∑ i : Fin n, sgn (σ i) * a i| ^ p)) := by
          have htp0 : t ^ p ≠ 0 := (rpow_pos_of_pos ht_pos _).ne'
          field_simp [htp0]
    _ ≤ (t ^ p)⁻¹ * (2 * (m.factorial : ℝ) * exp (1 / 2) + 1) :=
          mul_le_mul_of_nonneg_left hsum_p (by positivity)
    _ = (2 * (m.factorial : ℝ) * exp (1 / 2) + 1) * S2 ^ (p / 2) := by
          rw [htp_inv, mul_comm]

lemma d20 {ι : Type*} [Fintype ι] (w : ℝ) (hw : 0 ≤ w)
    (U : ι → ℝ) (hU : ∀ i, 0 ≤ U i) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {K S2 : ℝ} (hK : 0 < K) (hS2 : 0 ≤ S2)
    (h2 : w * ∑ i : ι, U i ^ 2 = S2)
    (h4 : w * ∑ i : ι, U i ^ 4 ≤ K * S2 ^ 2) :
    K ^ (-(2 - p) / 2) * S2 ^ (p / 2) ≤ w * ∑ i : ι, U i ^ p := by
  by_cases hS : S2 = 0
  · rw [hS, zero_rpow (by linarith)]
    simp only [mul_zero]
    exact mul_nonneg hw (Finset.sum_nonneg fun i _ => rpow_nonneg (hU i) _)
  have hS_pos : 0 < S2 := lt_of_le_of_ne hS2 (Ne.symm hS)
  let θ : ℝ := 2 / (4 - p)
  have h4p : 0 < 4 - p := by linarith
  have hθ_pos : 0 < θ := div_pos zero_lt_two h4p
  have hθ_lt : θ < 1 := (div_lt_one h4p).2 (by linarith)
  let q1 : ℝ := θ⁻¹
  let q2 : ℝ := (1 - θ)⁻¹
  have hq1_gt : 1 < q1 := (one_lt_inv₀ hθ_pos).2 hθ_lt
  have hconj : Real.HolderConjugate q1 q2 := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1_gt, ?_⟩
    simp only [q1, q2, inv_inv]
    ring
  have hsplit : ∀ i : ι, w * U i ^ 2 =
      ((w ^ θ * U i ^ (p * θ))) * ((w ^ (1 - θ) * U i ^ (4 * (1 - θ)))) := fun i => by
    have hU2 : U i ^ 2 = U i ^ (p * θ) * U i ^ (4 * (1 - θ)) := by
      rcases eq_or_lt_of_le (hU i) with h0 | hpos
      · rw [← h0, zero_pow (by norm_num), zero_rpow (by positivity), zero_mul]
      · rw [← rpow_add hpos, ← rpow_natCast]
        congr 1
        simp only [θ, Nat.cast_ofNat]
        field_simp [h4p.ne']
        ring
    have hw1 : w = w ^ θ * w ^ (1 - θ) := by
      rcases eq_or_lt_of_le hw with h0 | hpos
      · rw [← h0, zero_rpow hθ_pos.ne', zero_mul]
      · rw [← rpow_add hpos]
        simp
    calc
      w * U i ^ 2 = (w ^ θ * w ^ (1 - θ)) * (U i ^ (p * θ) * U i ^ (4 * (1 - θ))) := by
          rw [← hw1, ← hU2]
      _ = (w ^ θ * U i ^ (p * θ)) * (w ^ (1 - θ) * U i ^ (4 * (1 - θ))) := by ring
  have hholder := Real.inner_le_Lp_mul_Lq univ
    (fun i : ι => w ^ θ * U i ^ (p * θ))
    (fun i : ι => w ^ (1 - θ) * U i ^ (4 * (1 - θ))) hconj
  have hlhs : ∑ i : ι, (w ^ θ * U i ^ (p * θ)) * (w ^ (1 - θ) * U i ^ (4 * (1 - θ))) = S2 := by
    simp_rw [← hsplit, ← mul_sum, h2]
  have hr1 : ∑ i : ι, |w ^ θ * U i ^ (p * θ)| ^ q1 = w * ∑ i : ι, U i ^ p := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ w ^ θ * U i ^ (p * θ) :=
      mul_nonneg (rpow_nonneg hw _) (rpow_nonneg (hU i) _)
    rw [abs_of_nonneg hnn, mul_rpow (rpow_nonneg hw _) (rpow_nonneg (hU i) _),
      ← rpow_mul hw, ← rpow_mul (hU i)]
    simp only [q1, mul_inv_cancel₀ hθ_pos.ne', rpow_one, mul_assoc, mul_one]
  have hr2 : ∑ i : ι, |w ^ (1 - θ) * U i ^ (4 * (1 - θ))| ^ q2 = w * ∑ i : ι, U i ^ 4 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ w ^ (1 - θ) * U i ^ (4 * (1 - θ)) :=
      mul_nonneg (rpow_nonneg hw _) (rpow_nonneg (hU i) _)
    rw [abs_of_nonneg hnn, mul_rpow (rpow_nonneg hw _) (rpow_nonneg (hU i) _),
      ← rpow_mul hw, ← rpow_mul (hU i)]
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.2 hθ_lt.ne'
    simp only [q2, mul_inv_cancel₀ h1θ, rpow_one, mul_assoc, ← rpow_natCast]
    norm_num
  rw [hlhs, hr1, hr2] at hholder
  simp only [q1, q2, one_div, inv_inv] at hholder
  have hle : S2 ≤ (w * ∑ i : ι, U i ^ p) ^ θ * (K * S2 ^ 2) ^ (1 - θ) := by
    refine hholder.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg
      (mul_nonneg hw (Finset.sum_nonneg fun i _ => rpow_nonneg (hU i) _)) _))
    exact rpow_le_rpow (mul_nonneg hw (Finset.sum_nonneg fun i _ => pow_nonneg (hU i) 4)) h4
      (sub_nonneg.2 hθ_lt.le)
  have hE_pos : 0 < w * ∑ i : ι, U i ^ p := by
    by_contra hle0
    push Not at hle0
    have h0 : w * ∑ i : ι, U i ^ p = 0 := le_antisymm hle0
      (mul_nonneg hw (Finset.sum_nonneg fun i _ => rpow_nonneg (hU i) _))
    rw [h0, zero_rpow hθ_pos.ne', zero_mul] at hle
    linarith
  have hdiv : S2 * (K * S2 ^ 2) ^ (-(1 - θ)) ≤ (w * ∑ i : ι, U i ^ p) ^ θ := by
    have hpos2 : 0 < (K * S2 ^ 2) ^ (1 - θ) := rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity)]
    exact (mul_inv_le_iff₀ hpos2).2 (by simpa [mul_comm] using hle)
  have hrpow := rpow_le_rpow (by positivity) hdiv (inv_nonneg.2 hθ_pos.le)
  rw [← rpow_mul (by positivity), mul_inv_cancel₀ hθ_pos.ne', rpow_one] at hrpow
  have hlhs_simp : (S2 * (K * S2 ^ 2) ^ (-(1 - θ))) ^ θ⁻¹ = K ^ (-(2 - p) / 2) * S2 ^ (p / 2) := by
    rw [mul_rpow hS_pos.le (by positivity), mul_rpow hK.le (sq_nonneg S2),
      mul_rpow (by positivity) (by positivity), ← rpow_mul hK.le,
      ← rpow_mul (sq_nonneg S2), ← rpow_natCast S2 2, ← rpow_mul hS_pos.le,
      mul_left_comm (S2 ^ θ⁻¹), ← rpow_add hS_pos]
    congr 1
    · congr 1; simp only [θ]; field_simp [h4p.ne']; ring
    · congr 1; simp only [θ]; field_simp [h4p.ne']; ring
  rwa [hlhs_simp] at hrpow

lemma d2 (n : ℕ) (b : Fin n → Fin n → ℝ) :
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, b i j ^ 2 := by
  have hinner : ∀ σ : Fin n → Bool,
      ((2 : ℝ) ^ n)⁻¹ * ∑ τ : Fin n → Bool,
          (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) ^ 2 =
        ∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2 := fun σ => by
    have heq : ∀ τ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) =
          ∑ j : Fin n, sgn (τ j) * (∑ i : Fin n, sgn (σ i) * b i j) := fun τ => by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => by ring
    simp_rw [heq]
    exact d8 n (fun j => ∑ i : Fin n, sgn (σ i) * b i j)
  have h2 : ((2 : ℝ) ^ (2 * n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
    rw [two_mul, pow_add, mul_inv]
  rw [h2, mul_assoc, mul_sum]
  simp_rw [hinner]
  conv_lhs => rw [sum_comm]
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => d8 n (fun i => b i j)

lemma d11 (n : ℕ) (b : Fin n → Fin n → ℝ) :
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) ^ 4 ≤
      (48 * exp (1 / 2)) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ 2 := by
  let K4 : ℝ := 48 * exp (1 / 2)
  have hK4_pos : 0 < K4 := by positivity
  have hinner : ∀ σ : Fin n → Bool,
      ((2 : ℝ) ^ n)⁻¹ * ∑ τ : Fin n → Bool,
          (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) ^ 4 ≤
        K4 * (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ 2 := fun σ => by
    have heq : ∀ τ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) =
          ∑ j : Fin n, sgn (τ j) * (∑ i : Fin n, sgn (σ i) * b i j) := fun τ => by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => by ring
    simp_rw [heq]
    exact d1 n (fun j => ∑ i : Fin n, sgn (σ i) * b i j)
  have h2 : ((2 : ℝ) ^ (2 * n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
    rw [two_mul, pow_add, mul_inv]
  have hle1 : ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ *
        ∑ τ : Fin n → Bool, (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) ^ 4 ≤
      K4 * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ 2) := by
    rw [mul_left_comm K4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun σ _ => hinner σ
  have hcs : ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ 2 ≤
      K4 * (∑ j : Fin n, ∑ i : Fin n, b i j ^ 2) ^ 2 := by
    have hexp : ∀ σ : Fin n → Bool,
        (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ 2 =
          ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2 :=
      fun σ => by
        rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    have hswap : ∑ σ : Fin n → Bool, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2 =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ σ : Fin n → Bool,
          (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun j₁ _ => sum_comm
    rw [hswap, mul_sum]
    have hpair : ∀ j₁ j₂ : Fin n,
        ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2 ≤
          K4 * (∑ i : Fin n, b i j₁ ^ 2) * (∑ i : Fin n, b i j₂ ^ 2) := fun j₁ j₂ => by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun σ : Fin n → Bool => (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2)
        (fun σ : Fin n → Bool => (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2)
      have hsq1 : (∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 *
          (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2) ^ 2 ≤
          (K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₁ ^ 2) ^ 2) *
            (K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₂ ^ 2) ^ 2) := by
        have h4a := d1 n (fun i => b i j₁)
        have h4b := d1 n (fun i => b i j₂)
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have ha' : ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2) ^ 2 ≤
            K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₁ ^ 2) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h4a h2n.le
          rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul] at hmul
          calc
            ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2) ^ 2
              = ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 4 := by
                  simp_rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ n * (K4 * (∑ i : Fin n, b i j₁ ^ 2) ^ 2) := hmul
            _ = K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₁ ^ 2) ^ 2 := by ring
        have hb' : ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2) ^ 2 ≤
            K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₂ ^ 2) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h4b h2n.le
          rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul] at hmul
          calc
            ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2) ^ 2
              = ∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 4 := by
                  simp_rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ n * (K4 * (∑ i : Fin n, b i j₂ ^ 2) ^ 2) := hmul
            _ = K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₂ ^ 2) ^ 2 := by ring
        exact hcs1.trans (mul_le_mul ha' hb' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity))
      have hsq2 : (∑ σ : Fin n → Bool, (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 *
          (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2) ^ 2 ≤
          (K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₁ ^ 2) * (∑ i : Fin n, b i j₂ ^ 2)) ^ 2 := by
        convert hsq1 using 1
        ring
      have hrt := Real.le_sqrt_of_sq_le hsq2
      rw [Real.sqrt_sq (by positivity)] at hrt
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc
        ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2
          ≤ ((2 : ℝ) ^ n)⁻¹ * (K4 * (2 : ℝ) ^ n * (∑ i : Fin n, b i j₁ ^ 2) * (∑ i : Fin n, b i j₂ ^ 2)) :=
            mul_le_mul_of_nonneg_left hrt (by positivity)
        _ = K4 * (∑ i : Fin n, b i j₁ ^ 2) * (∑ i : Fin n, b i j₂ ^ 2) := by
            field_simp [h2n.ne']
    calc
      ∑ j₁ : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ j₂ : Fin n, ∑ σ : Fin n → Bool,
          (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2
        = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            (∑ i : Fin n, sgn (σ i) * b i j₁) ^ 2 * (∑ i : Fin n, sgn (σ i) * b i j₂) ^ 2 := by
            refine sum_congr rfl fun _ _ => mul_sum _ _ _
      _ ≤ ∑ j₁ : Fin n, ∑ j₂ : Fin n, K4 * (∑ i : Fin n, b i j₁ ^ 2) * (∑ i : Fin n, b i j₂ ^ 2) := by
            exact sum_le_sum fun j₁ _ => sum_le_sum fun j₂ _ => hpair j₁ j₂
      _ = K4 * (∑ j : Fin n, ∑ i : Fin n, b i j ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            simp_rw [mul_assoc, ← mul_sum]
  have hsum_comm : ∑ j : Fin n, ∑ i : Fin n, b i j ^ 2 = ∑ i : Fin n, ∑ j : Fin n, b i j ^ 2 :=
    sum_comm
  rw [hsum_comm] at hcs
  calc
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) ^ 4
      ≤ K4 * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
          (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ 2) := by
          simpa [h2, mul_assoc, mul_sum] using hle1
    _ ≤ K4 * (K4 * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hK4_pos.le
    _ = (48 * exp (1 / 2)) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ 2 := by
          simp only [K4]; ring

lemma d4 {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (n : ℕ) (b : Fin n → Fin n → ℝ) :
    ((48 * exp (1 / 2)) ^ 2) ^ (-(2 - p) / 2) * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ (p / 2) ≤
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        |∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j| ^ p := by
  let U : (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun k => |∑ i : Fin n, ∑ j : Fin n, sgn (k.1 i) * sgn (k.2 j) * b i j|
  have h2 : ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : (Fin n → Bool) × (Fin n → Bool), U k ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, b i j ^ 2 := by
    rw [sum_prod_type]
    simpa [U, sq_abs] using d2 n b
  have h4 : ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : (Fin n → Bool) × (Fin n → Bool), U k ^ 4 ≤
      (48 * exp (1 / 2)) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ 2 := by
    rw [sum_prod_type]
    have hpow4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [U, hpow4] using d11 n b
  have hres := d20 ((2 : ℝ) ^ (2 * n))⁻¹ (by positivity) U
    (fun _ => abs_nonneg _) hp1 hp2 (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 h4
  rwa [sum_prod_type] at hres

lemma d10 {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (b : Fin n → Fin n → ℝ) :
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        |∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j| ^ p ≤
      (2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) + 1) ^ 2 *
        (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ (p / 2) := by
  let B : ℝ := 2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) + 1
  have hB_pos : 0 < B := by positivity
  have hp0 : 0 < p := by linarith
  have hinner : ∀ σ : Fin n → Bool,
      ((2 : ℝ) ^ n)⁻¹ * ∑ τ : Fin n → Bool,
          |∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j| ^ p ≤
        B * (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ (p / 2) := fun σ => by
    have heq : ∀ τ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j) =
          ∑ j : Fin n, sgn (τ j) * (∑ i : Fin n, sgn (σ i) * b i j) := fun τ => by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => by ring
    simp_rw [heq]
    exact d19 n (fun j => ∑ i : Fin n, sgn (σ i) * b i j) hp
  have h2 : ((2 : ℝ) ^ (2 * n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
    rw [two_mul, pow_add, mul_inv]
  have hle1 : ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        |∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j| ^ p ≤
      B * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ (p / 2)) := by
    rw [h2, mul_assoc, mul_left_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun σ _ => hinner σ
  have hr : 1 ≤ p / 2 := by linarith
  have hq_pos : 0 < p / 2 := by linarith
  let r : ℝ := p / 2
  let qr : ℝ≥0∞ := ENNReal.ofReal r
  have : Fact (1 ≤ qr) := ⟨by simpa [qr] using ENNReal.ofReal_le_ofReal hr⟩
  have l : qr.toReal = r := ENNReal.toReal_ofReal hq_pos.le
  let v : Fin n → PiLp qr (fun _ : Fin n → Bool => ℝ) := fun j =>
    WithLp.toLp qr (fun σ : Fin n → Bool => (∑ i : Fin n, sgn (σ i) * b i j) ^ 2)
  have hv_norm : ∀ j : Fin n, ‖v j‖ = (∑ σ : Fin n → Bool,
      ((∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) := fun j => by
    rw [PiLp.norm_eq_sum (by rw [l]; exact hq_pos)]
    simp only [l, v, norm_eq_abs, abs_sq, one_div]
  have hsum_norm : ‖∑ j : Fin n, v j‖ = (∑ σ : Fin n → Bool,
      (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) := by
    rw [PiLp.norm_eq_sum (by rw [l]; exact hq_pos)]
    simp only [l, one_div]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    have hval : (∑ j : Fin n, v j).ofLp σ = ∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2 := by
      simp [v]
    rw [hval, norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have htri : (∑ σ : Fin n → Bool,
      (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) ≤
      ∑ j : Fin n, (∑ σ : Fin n → Bool,
        ((∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) := by
    rw [← hsum_norm]
    simp_rw [← hv_norm]
    exact norm_sum_le univ v
  have h1d : ∀ j : Fin n,
      (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) ≤
        B ^ (1 / r) * (∑ i : Fin n, b i j ^ 2) := fun j => by
    have hupp := d19 n (fun i => b i j) hp
    have heq : ∀ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r =
        |∑ i : Fin n, sgn (σ i) * b i j| ^ p := fun σ => by
      rw [← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
      congr 1; simp [r]; ring
    simp_rw [heq]
    have hrpow := rpow_le_rpow (by positivity) hupp (by positivity : 0 ≤ 1 / r)
    rw [mul_rpow hB_pos.le (by positivity), ← rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hrpow
    have hexp : (p / 2) * (1 / r) = 1 := by simp [r]; field_simp [hp0.ne']
    rwa [hexp, rpow_one] at hrpow
  have hcomb : (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
      (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) ≤
      B ^ (1 / r) * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => rpow_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)]
    calc
      (((2 : ℝ) ^ n)⁻¹) ^ (1 / r) *
          (∑ σ : Fin n → Bool, (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r)
        ≤ (((2 : ℝ) ^ n)⁻¹) ^ (1 / r) * ∑ j : Fin n, (∑ σ : Fin n → Bool,
            ((∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ∑ j : Fin n, (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            ((∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ r) ^ (1 / r) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => rpow_nonneg (sq_nonneg _) _)]
      _ ≤ ∑ j : Fin n, B ^ (1 / r) * (∑ i : Fin n, b i j ^ 2) := by
          gcongr with j _
          exact h1d j
      _ = B ^ (1 / r) * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) := by
          rw [← mul_sum, sum_comm]
  have hraised := rpow_le_rpow (by positivity) hcomb hq_pos.le
  rw [← rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', rpow_one,
    mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← rpow_mul hB_pos.le, one_div_mul_cancel hq_pos.ne', rpow_one] at hraised
  calc
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        |∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * b i j| ^ p
      ≤ B * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
          (∑ j : Fin n, (∑ i : Fin n, sgn (σ i) * b i j) ^ 2) ^ (p / 2)) := hle1
    _ ≤ B * (B * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hraised hB_pos.le
    _ = B ^ 2 * (∑ i : Fin n, ∑ j : Fin n, b i j ^ 2) ^ (p / 2) := by ring

lemma d13 {X : Type} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : 0 < p) {g : X → ℝ} (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p = ∫ x : X, |g x| ^ p ∂μ := by
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun x : X => |g x| ^ p) μ := by
    simpa [norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hg.integrable_norm_rpow hq0 hqtop
  have hnn : 0 ≤ᵐ[μ] fun x : X => |g x| ^ p :=
    Filter.Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _
  have hlint : ∫⁻ x : X, ‖g x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x : X, |g x| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop, ENNReal.toReal_ofReal hp.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
      (by positivity),
    ENNReal.toReal_ofReal (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _),
    ← rpow_mul (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', rpow_one]

lemma d18 {X : Type} [MeasurableSpace X] (μ : Measure X) {q : ENNReal} (_hq : 1 ≤ q)
    {ι : Type*} (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, MemLp (g i) q μ) :
    MemLp (fun x => ∑ i ∈ s, g i x) q μ :=
  MeasureTheory.memLp_finsetSum s hg

lemma d5 {X : Type} [MeasurableSpace X] (μ : Measure X) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (f : Fin n → Fin n → X → ℝ) (hf : ∀ i j, MemLp (f i j) (ENNReal.ofReal p) μ) :
    MemLp (fun x => sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)) (ENNReal.ofReal p) μ := by
  have hsum_mem : MemLp (fun x => ∑ i : Fin n, ∑ j : Fin n, |f i j x|) (ENNReal.ofReal p) μ := by
    refine d18 μ (by simpa using ENNReal.ofReal_le_ofReal hp) univ
      (fun i x => ∑ j : Fin n, |f i j x|) fun i _ =>
      d18 μ (by simpa using ENNReal.ofReal_le_ofReal hp) univ
        (fun j x => |f i j x|) fun j _ => by simpa [norm_eq_abs] using (hf i j).norm
  have haes : AEStronglyMeasurable
      (fun x => sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)) μ := by
    have h1 : AEStronglyMeasurable (fun x => ∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2) μ := by
      have hsum_fn : (fun x => ∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, fun x => f i j x ^ 2 := by
        ext x; simp
      rw [hsum_fn]
      exact aestronglyMeasurable_sum (M := ℝ) (univ : Finset (Fin n)) fun i _ =>
        aestronglyMeasurable_sum (M := ℝ) (univ : Finset (Fin n)) fun j _ =>
          (hf i j).aestronglyMeasurable.pow 2
    exact Real.continuous_sqrt.comp_aestronglyMeasurable h1
  refine hsum_mem.mono' haes (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), Real.sqrt_le_left
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hsq : ∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, |f i j x|) ^ 2 := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2
        = ∑ k : Fin n × Fin n, |f k.1 k.2 x| ^ 2 := by
            rw [sum_prod_type]
            simp only [sq_abs]
      _ ≤ (∑ k : Fin n × Fin n, |f k.1 k.2 x|) ^ 2 := by
            refine Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => abs_nonneg _)
      _ = (∑ i : Fin n, ∑ j : Fin n, |f i j x|) ^ 2 := by
            rw [sum_prod_type]
  exact hsq

lemma d6 {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {r : ℝ} (hr : 1 ≤ r) :
    ((card ι : ℝ)⁻¹ * ∑ i : ι, g i) ^ r ≤ (card ι : ℝ)⁻¹ * ∑ i : ι, g i ^ r := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow univ g hr
  simp_rw [abs_of_nonneg (hg _)] at h
  have hc : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have hrpow : ((card ι : ℝ)⁻¹ * ∑ i : ι, g i) ^ r =
      ((card ι : ℝ) ^ r)⁻¹ * (∑ i : ι, g i) ^ r := by
    rw [mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => hg i), Real.inv_rpow hc.le]
  rw [hrpow]
  calc
    ((card ι : ℝ) ^ r)⁻¹ * (∑ i : ι, g i) ^ r
      ≤ ((card ι : ℝ) ^ r)⁻¹ * ((card ι : ℝ) ^ (r - 1) * ∑ i : ι, g i ^ r) :=
          mul_le_mul_of_nonneg_left h (by positivity)
    _ = (card ι : ℝ)⁻¹ * ∑ i : ι, g i ^ r := by
          have hpow : (card ι : ℝ) ^ (r - 1) = (card ι : ℝ) ^ r * (card ι : ℝ)⁻¹ := by
            rw [Real.rpow_sub hc, rpow_one, div_eq_mul_inv]
          rw [hpow]
          have hcr0 : (card ι : ℝ) ^ r ≠ 0 := (rpow_pos_of_pos hc _).ne'
          field_simp [hcr0]

lemma d9 {p : ℝ} (hp : 2 ≤ p)
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (n : ℕ) (f : Fin n → Fin n → X → ℝ) (hf : ∀ i j, MemLp (f i j) (ENNReal.ofReal p) μ) :
    let K := (Fin n → Bool) × (Fin n → Bool)
    let S : K → X → ℝ := fun k x => ∑ i : Fin n, ∑ j : Fin n, sgn (k.1 i) * sgn (k.2 j) * f i j x
    let d : X → ℝ := fun x => sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)
    let C : ℝ := (2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) + 1) ^ 4
    1 * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 ∧
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      C * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 := by
  intro K S d C
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hS_mem : ∀ k : K, MemLp (S k) (ENNReal.ofReal p) μ := fun k =>
    d18 μ hq1 univ _ fun i _ =>
      d18 μ hq1 univ _ fun j _ => (hf i j).const_mul _
  have hsq_mem : MemLp d (ENNReal.ofReal p) μ := d5 μ hp1 n f hf
  have hlow : 1 * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 := by
    rw [one_mul]
    let q2 : ℝ≥0∞ := ENNReal.ofReal (p / 2)
    have hq2_ge1 : (1 : ℝ≥0∞) ≤ q2 := by
      simpa [q2] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ p / 2)
    have hq2_ne0 : q2 ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
    have hq2_top : q2 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hS2_mem : ∀ k : K, MemLp (fun x => ((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2) q2 μ := fun k => by
      have hSk := hS_mem k
      have hint : Integrable (fun x => |S k x| ^ p) μ := by
        simpa [norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
          hSk.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
      have hmem2 : MemLp (fun x => S k x ^ 2) q2 μ := by
        refine ⟨(hSk.aestronglyMeasurable.pow 2), ?_⟩
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq2_ne0 hq2_top,
          ENNReal.toReal_ofReal (by linarith)]
        have heq : (fun x => ‖S k x ^ 2‖ₑ ^ (p / 2)) = fun x => ENNReal.ofReal (|S k x| ^ p) := by
          ext x
          rw [Real.enorm_eq_ofReal_abs, abs_sq, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
            ← sq_abs (S k x), ← rpow_natCast |S k x| 2, ← rpow_mul (abs_nonneg _)]
          congr 2; ring
        rw [heq]
        have hnn : 0 ≤ᵐ[μ] fun x => |S k x| ^ p :=
          Filter.Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        exact ENNReal.ofReal_lt_top
      exact hmem2.const_mul _
    have hsum_eq : (fun x => d x ^ 2) = fun x => ∑ k : K, ((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2 := by
      ext x
      rw [sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        ← mul_sum, sum_prod_type]
      exact (d2 n (fun i j => f i j x)).symm
    have htri := eLpNorm_sum_le (s := (univ : Finset K))
      (f := fun k x => ((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2)
      (fun k _ => (hS2_mem k).aestronglyMeasurable) hq2_ge1
    have hsum_fn : (∑ k : K, fun x => ((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2) = fun x => d x ^ 2 := by
      ext x
      simpa using (congrFun hsum_eq x).symm
    rw [hsum_fn] at htri
    have hsq_eLp : (eLpNorm (fun x => d x ^ 2) q2 μ).toReal =
        (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 := by
      have hp2_pos : 0 < p / 2 := by linarith
      have hsq2_mem : MemLp (fun x => d x ^ 2) q2 μ := by
        rw [hsum_eq]; exact d18 μ hq2_ge1 univ _ fun k _ => hS2_mem k
      have he1 := d13 μ hp2_pos hsq2_mem
      have he2 := d13 μ hp0 hsq_mem
      have hint_eq : ∫ x, |d x ^ 2| ^ (p / 2) ∂μ = ∫ x, |d x| ^ p ∂μ := by
        congr 1; ext x
        rw [abs_sq, ← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
        congr 1; ring
      rw [hint_eq, ← he2] at he1
      have hr := congrArg (fun t : ℝ => t ^ (2 / p)) he1
      rw [← rpow_mul ENNReal.toReal_nonneg, ← rpow_mul ENNReal.toReal_nonneg,
        show (p / 2) * (2 / p) = 1 from by field_simp [hp0.ne'],
        show p * (2 / p) = 2 from by field_simp [hp0.ne'],
        rpow_one, rpow_two] at hr
      exact hr
    have hSk_eLp : ∀ k : K, (eLpNorm (fun x => ((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2) q2 μ).toReal =
        ((2 : ℝ) ^ (2 * n))⁻¹ * (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 := fun k => by
      have hp2_pos : 0 < p / 2 := by linarith
      have he1 := d13 μ hp2_pos (hS2_mem k)
      have he2 := d13 μ hp0 (hS_mem k)
      have hint_eq : ∫ x, |((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2| ^ (p / 2) ∂μ =
          (((2 : ℝ) ^ (2 * n))⁻¹) ^ (p / 2) * ∫ x, |S k x| ^ p ∂μ := by
        have hconst : ∀ x, |((2 : ℝ) ^ (2 * n))⁻¹ * S k x ^ 2| ^ (p / 2) =
            (((2 : ℝ) ^ (2 * n))⁻¹) ^ (p / 2) * |S k x| ^ p := fun x => by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (2 * n))⁻¹),
            mul_rpow (by positivity) (abs_nonneg _), abs_sq, ← sq_abs (S k x),
            ← rpow_natCast |S k x| 2, ← rpow_mul (abs_nonneg _)]
          congr 2; ring
        simp_rw [hconst, integral_const_mul]
      rw [hint_eq, ← he2] at he1
      have hr := congrArg (fun t : ℝ => t ^ (2 / p)) he1
      rw [← rpow_mul ENNReal.toReal_nonneg,
        mul_rpow (by positivity) (rpow_nonneg ENNReal.toReal_nonneg _),
        ← rpow_mul (by positivity), ← rpow_mul ENNReal.toReal_nonneg,
        show (p / 2) * (2 / p) = 1 from by field_simp [hp0.ne'],
        show p * (2 / p) = 2 from by field_simp [hp0.ne'],
        rpow_one, rpow_one, rpow_two] at hr
      exact hr
    have htoReal := ENNReal.toReal_mono
      (ENNReal.sum_lt_top.2 fun k _ => (hS2_mem k).eLpNorm_lt_top).ne htri
    rw [ENNReal.toReal_sum (fun k _ => (hS2_mem k).eLpNorm_lt_top.ne), hsq_eLp] at htoReal
    simp_rw [hSk_eLp, ← mul_sum] at htoReal
    exact htoReal
  have hupp : ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      C * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 := by
    let B : ℝ := 2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) + 1
    have hB_pos : 0 < B := by positivity
    have hcard : (card K : ℝ) = (2 : ℝ) ^ (2 * n) := by
      simp [K, Fintype.card_prod, card_bool, two_mul, pow_add]
    have hjens := d6 (ι := K)
      (fun k => (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2)
      (fun _ => sq_nonneg _) (by linarith : 1 ≤ p / 2)
    rw [hcard] at hjens
    have hrpow_k : ∀ k : K, ((eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2) ^ (p / 2) =
        ∫ x, |S k x| ^ p ∂μ := fun k => by
      rw [← rpow_natCast, ← rpow_mul ENNReal.toReal_nonneg,
        show (2 : ℕ) * (p / 2) = p by norm_num; ring]
      exact d13 μ hp0 (hS_mem k)
    simp_rw [hrpow_k] at hjens
    have o : ∀ k ∈ (univ : Finset K), Integrable (fun x => |S k x| ^ p) μ := fun k _ => by
      simpa [norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
        (hS_mem k).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
    rw [← integral_finsetSum _ o, ← integral_const_mul] at hjens
    have hpt : ∀ x, ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, |S k x| ^ p ≤ B ^ 2 * |d x| ^ p := fun x => by
      rw [sum_prod_type]
      have h2d := d10 hp n (fun i j => f i j x)
      have hsq_eq : (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2) ^ (p / 2) = |d x| ^ p := by
        rw [abs_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow,
          ← rpow_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        congr 1; ring
      simpa [B, hsq_eq] using h2d
    have hint_sq : Integrable (fun x => B ^ 2 * |d x| ^ p) μ := by
      have h1 : Integrable (fun x => |d x| ^ p) μ := by
        simpa [norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
          hsq_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
      exact h1.const_mul _
    have hint_lhs : Integrable (fun x => ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, |S k x| ^ p) μ :=
      (integrable_finsetSum _ o).const_mul _
    have hint_le : ∫ x, ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, |S k x| ^ p ∂μ ≤
        B ^ 2 * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ p := by
      rw [d13 μ hp0 hsq_mem, ← integral_const_mul]
      exact integral_mono hint_lhs hint_sq hpt
    have hcomb := hjens.trans hint_le
    have hfinal := rpow_le_rpow (by positivity) hcomb (by positivity : 0 ≤ 2 / p)
    rw [← rpow_mul (by positivity), show (p / 2) * (2 / p) = 1 from by field_simp [hp0.ne'],
      rpow_one, mul_rpow (sq_nonneg B) (rpow_nonneg ENNReal.toReal_nonneg _),
      ← rpow_mul ENNReal.toReal_nonneg, show p * (2 / p) = 2 from by field_simp [hp0.ne'],
      rpow_two] at hfinal
    have hB4 : (B ^ 2) ^ (2 / p) ≤ B ^ 4 := by
      have hB1 : 1 ≤ B := by linarith [show 0 ≤ 2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) by positivity]
      have hexp : 2 * (2 / p) ≤ (4 : ℝ) := by
        have : 2 / p ≤ 1 := (div_le_one hp0).2 hp
        linarith
      rw [← rpow_natCast, ← rpow_mul hB_pos.le]
      have h4 : B ^ 4 = B ^ (4 : ℝ) := (rpow_natCast B 4).symm
      rw [h4]
      exact rpow_le_rpow_of_exponent_le hB1 hexp
    refine hfinal.trans (mul_le_mul_of_nonneg_right hB4 (sq_nonneg _))
  exact ⟨hlow, hupp⟩

lemma d3 {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (n : ℕ) (f : Fin n → Fin n → X → ℝ) (hf : ∀ i j, MemLp (f i j) (ENNReal.ofReal p) μ) :
    let K := (Fin n → Bool) × (Fin n → Bool)
    let S : K → X → ℝ := fun k x => ∑ i : Fin n, ∑ j : Fin n, sgn (k.1 i) * sgn (k.2 j) * f i j x
    let d : X → ℝ := fun x => sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)
    let c : ℝ := (48 * exp (1 / 2)) ^ (-4 : ℝ)
    c * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 ∧
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      1 * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 := by
  intro K S d c
  have hp0 : 0 < p := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hS_mem : ∀ k : K, MemLp (S k) (ENNReal.ofReal p) μ := fun k =>
    d18 μ hq1 univ _ fun i _ =>
      d18 μ hq1 univ _ fun j _ => (hf i j).const_mul _
  have hsq_mem : MemLp d (ENNReal.ofReal p) μ := d5 μ hp1 n f hf
  have o : ∀ k ∈ (univ : Finset K), Integrable (fun x => |S k x| ^ p) μ := fun k _ => by
    simpa [norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      (hS_mem k).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
  have hlow : c * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 := by
    let K4 : ℝ := 48 * exp (1 / 2)
    have hK4_gt1 : 1 ≤ K4 := by
      have : 1 ≤ exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
      linarith
    have hcard : (card K : ℝ) = (2 : ℝ) ^ (2 * n) := by
      simp [K, Fintype.card_prod, card_bool, two_mul, pow_add]
    have hjens := d6 (ι := K)
      (fun k => (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ p)
      (fun _ => rpow_nonneg ENNReal.toReal_nonneg _) ((one_le_div hp0).2 hp2.le)
    rw [hcard] at hjens
    have hrpow_k : ∀ k : K, ((eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ p) ^ (2 / p) =
        (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 := fun k => by
      rw [← rpow_mul ENNReal.toReal_nonneg, show p * (2 / p) = 2 from by field_simp [hp0.ne'],
        rpow_two]
    simp_rw [hrpow_k] at hjens
    have he_k : ∀ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, |S k x| ^ p ∂μ :=
      fun k => d13 μ hp0 (hS_mem k)
    simp_rw [he_k] at hjens
    rw [← integral_finsetSum _ o, ← integral_const_mul] at hjens
    have hpt : ∀ x, (K4 ^ 2) ^ (-(2 - p) / 2) * |d x| ^ p ≤
        ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, |S k x| ^ p := fun x => by
      rw [sum_prod_type]
      have h2d := d4 hp1 hp2 n (fun i j => f i j x)
      have hsq_eq : (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2) ^ (p / 2) = |d x| ^ p := by
        rw [abs_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow,
          ← rpow_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        congr 1; ring
      simpa [K4, hsq_eq] using h2d
    have hint_sq : Integrable (fun x => (K4 ^ 2) ^ (-(2 - p) / 2) * |d x| ^ p) μ := by
      have h1 : Integrable (fun x => |d x| ^ p) μ := by
        simpa [norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
          hsq_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
      exact h1.const_mul _
    have hint_rhs : Integrable (fun x => ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, |S k x| ^ p) μ :=
      (integrable_finsetSum _ o).const_mul _
    have hint_le : (K4 ^ 2) ^ (-(2 - p) / 2) * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ p ≤
        ∫ x, ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, |S k x| ^ p ∂μ := by
      rw [d13 μ hp0 hsq_mem, ← integral_const_mul]
      exact integral_mono hint_sq hint_rhs hpt
    have hrpow := rpow_le_rpow (by positivity) hint_le (by positivity : 0 ≤ 2 / p)
    have hcomb := hrpow.trans hjens
    rw [mul_rpow (by positivity) (rpow_nonneg ENNReal.toReal_nonneg _),
      ← rpow_mul ENNReal.toReal_nonneg, show p * (2 / p) = 2 from by field_simp [hp0.ne'],
      rpow_two] at hcomb
    have hc_le : c ≤ ((K4 ^ 2) ^ (-(2 - p) / 2)) ^ (2 / p) := by
      rw [← rpow_mul (by positivity)]
      have hK4_sq : (K4 ^ 2) ^ (-(2 - p) / 2 * (2 / p)) = K4 ^ (2 * (-(2 - p) / 2 * (2 / p))) := by
        rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      rw [hK4_sq]
      refine rpow_le_rpow_of_exponent_le hK4_gt1 ?_
      have hexp : 2 * (-(2 - p) / 2 * (2 / p)) = -(2 * (2 - p) / p) := by ring
      rw [hexp]
      have hle2 : 2 * (2 - p) / p ≤ 4 := by
        rw [div_le_iff₀ hp0]
        linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans hcomb
  have hupp : ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 ≤
      1 * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 := by
    rw [one_mul]
    let r : ℝ := 2 / p
    have hr_ge1 : 1 ≤ r := (one_le_div hp0).2 hp2.le
    have hr_pos : 0 < r := by linarith
    let qr : ℝ≥0∞ := ENNReal.ofReal r
    have : Fact (1 ≤ qr) := ⟨by simpa [qr] using ENNReal.ofReal_le_ofReal hr_ge1⟩
    let Ψ : X → PiLp qr (fun _ : K => ℝ) := fun x => WithLp.toLp qr (fun k : K => |S k x| ^ p)
    have hΨ_norm : ∀ x, ‖Ψ x‖ = ((2 : ℝ) ^ (2 * n)) ^ (p / 2) * |d x| ^ p := fun x => by
      rw [PiLp.norm_eq_sum (by simpa [qr, ENNReal.toReal_ofReal hr_pos.le] using hr_pos)]
      simp only [qr, ENNReal.toReal_ofReal hr_pos.le, Ψ, norm_eq_abs,
        abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), one_div]
      have hpow_k : ∀ k : K, (|S k x| ^ p) ^ r = S k x ^ 2 := fun k => by
        rw [← rpow_mul (abs_nonneg _), show p * r = 2 from by simp [r]; field_simp [hp0.ne'],
          rpow_two, sq_abs]
      simp_rw [hpow_k]
      rw [sum_prod_type]
      dsimp only [S]
      have h2d := d2 n (fun i j => f i j x)
      have h2n : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
      have hsum : ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
            (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * f i j x) ^ 2 =
          (2 : ℝ) ^ (2 * n) * |d x| ^ 2 := by
        calc
          ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
              (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * f i j x) ^ 2
            = (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
                (∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * f i j x) ^ 2) := by
                field_simp [h2n.ne']
          _ = (2 : ℝ) ^ (2 * n) * ∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2 := by rw [h2d]
          _ = (2 : ℝ) ^ (2 * n) * |d x| ^ 2 := by
                rw [abs_of_nonneg (sqrt_nonneg _), sq_sqrt
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hsum, mul_rpow h2n.le (sq_nonneg _), show r⁻¹ = p / 2 from by simp [r]]
      congr 1
      rw [← rpow_natCast, ← rpow_mul (abs_nonneg _)]
      congr 1; ring
    have hΨ_meas : AEStronglyMeasurable Ψ μ := by
      have hsum_eq : Ψ = ∑ k : K, fun x => (|S k x| ^ p) •
          WithLp.toLp qr (Pi.single k (1 : ℝ)) := by
        ext x k
        simp [Ψ, Pi.single_apply]
      rw [hsum_eq]
      exact aestronglyMeasurable_sum univ fun k _ =>
        (o k (mem_univ k)).aestronglyMeasurable.smul_const _
    have hΨ_int : Integrable Ψ μ := by
      refine ⟨hΨ_meas, ?_⟩
      have hsq_int : Integrable (fun x => ((2 : ℝ) ^ (2 * n)) ^ (p / 2) * |d x| ^ p) μ := by
        have h1 : Integrable (fun x => |d x| ^ p) μ := by
          simpa [norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
            hsq_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
        exact h1.const_mul _
      rw [HasFiniteIntegral]
      have heq : (fun x => ‖Ψ x‖ₑ) = fun x => ‖((2 : ℝ) ^ (2 * n)) ^ (p / 2) * |d x| ^ p‖ₑ := by
        ext x
        rw [← ofReal_norm (Ψ x), ← ofReal_norm, hΨ_norm x, Real.norm_of_nonneg (by positivity)]
      rw [heq]
      exact hsq_int.hasFiniteIntegral
    have hmink := norm_integral_le_integral_norm (μ := μ) Ψ
    have hproj : ∀ k : K, (∫ x, Ψ x ∂μ).ofLp k = ∫ x, |S k x| ^ p ∂μ := fun k => by
      have hL := (PiLp.proj (𝕜 := ℝ) qr (fun _ : K => ℝ) k).integral_comp_comm hΨ_int
      simpa [Ψ] using hL.symm
    have hlhs_norm : ‖∫ x, Ψ x ∂μ‖ =
        (∑ k : K, ((eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ p) ^ r) ^ (1 / r) := by
      rw [PiLp.norm_eq_sum (by simpa [qr, ENNReal.toReal_ofReal hr_pos.le] using hr_pos)]
      simp only [qr, ENNReal.toReal_ofReal hr_pos.le, one_div]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [hproj k, norm_eq_abs, ← d13 μ hp0 (hS_mem k),
        abs_of_nonneg (rpow_nonneg ENNReal.toReal_nonneg _)]
    have hrhs_int : ∫ x, ‖Ψ x‖ ∂μ =
        ((2 : ℝ) ^ (2 * n)) ^ (p / 2) * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ p := by
      simp_rw [hΨ_norm]
      rw [integral_const_mul, d13 μ hp0 hsq_mem]
    rw [hlhs_norm, hrhs_int] at hmink
    have hrpow := rpow_le_rpow (by positivity) hmink hr_pos.le
    rw [← rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', rpow_one,
      mul_rpow (by positivity) (rpow_nonneg ENNReal.toReal_nonneg _),
      ← rpow_mul (by positivity), ← rpow_mul ENNReal.toReal_nonneg,
      show (p / 2) * r = 1 from by simp [r]; field_simp [hp0.ne'],
      show p * r = 2 from by simp [r]; field_simp [hp0.ne'],
      rpow_one, rpow_two] at hrpow
    have heach_k : ∀ k : K, ((eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ p) ^ r =
        (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2 := fun k => by
      rw [← rpow_mul ENNReal.toReal_nonneg,
        show p * r = 2 from by simp [r]; field_simp [hp0.ne'], rpow_two]
    simp_rw [heach_k] at hrpow
    have h2n : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
    calc
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ k : K, (eLpNorm (S k) (ENNReal.ofReal p) μ).toReal ^ 2
        ≤ ((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ (2 * n) * (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (eLpNorm d (ENNReal.ofReal p) μ).toReal ^ 2 := by field_simp [h2n.ne']
  exact ⟨hlow, hupp⟩

end OMA.P280393

open OMA.P280393 MeasureTheory ProbabilityTheory
open scoped ENNReal
open Real Fintype

theorem OMA.solution : type_of% @OMA.S_mo_280393.main := by
  intro p hp
  by_cases hp2 : 2 ≤ p
  · refine ⟨1, (2 * ((Nat.ceil p).factorial : ℝ) * exp (1 / 2) + 1) ^ 4, by norm_num, by positivity, ?_⟩
    intro X Ω _ _ μ P _ n ε hmeas hindep hval hprob f hf
    let S : Ω × Ω → X → ℝ := fun q x =>
      ∑ i : Fin n, ∑ j : Fin n, ε i q.1 * ε j q.2 * f i j x
    let d : X → ℝ := fun x => sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)
    have hred : ∫ q : Ω × Ω, (eLpNorm (S q) (ENNReal.ofReal p) μ).toReal ^ 2 ∂(P.prod P) =
        ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
          (eLpNorm (fun x => ∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * f i j x)
            (ENNReal.ofReal p) μ).toReal ^ 2 := by
      let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v =>
        (eLpNorm (fun x => ∑ i : Fin n, ∑ j : Fin n, u i * v j * f i j x)
          (ENNReal.ofReal p) μ).toReal ^ 2
      exact d7 P n ε hmeas hindep hval hprob G
    dsimp only at hred ⊢
    rw [hred]
    simpa [sum_prod_type] using d9 hp2 μ n f hf
  · push Not at hp2
    refine ⟨(48 * exp (1 / 2)) ^ (-4 : ℝ), 1, by positivity, by norm_num, ?_⟩
    intro X Ω _ _ μ P _ n ε hmeas hindep hval hprob f hf
    let S : Ω × Ω → X → ℝ := fun q x =>
      ∑ i : Fin n, ∑ j : Fin n, ε i q.1 * ε j q.2 * f i j x
    let d : X → ℝ := fun x => sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)
    have hred : ∫ q : Ω × Ω, (eLpNorm (S q) (ENNReal.ofReal p) μ).toReal ^ 2 ∂(P.prod P) =
        ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
          (eLpNorm (fun x => ∑ i : Fin n, ∑ j : Fin n, sgn (σ i) * sgn (τ j) * f i j x)
            (ENNReal.ofReal p) μ).toReal ^ 2 := by
      let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v =>
        (eLpNorm (fun x => ∑ i : Fin n, ∑ j : Fin n, u i * v j * f i j x)
          (ENNReal.ofReal p) μ).toReal ^ 2
      exact d7 P n ε hmeas hindep hval hprob G
    dsimp only at hred ⊢
    rw [hred]
    simpa [sum_prod_type] using d3 hp hp2 μ n f hf
