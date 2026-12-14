import OMAStatements.S_mo_259520

/- Crux: for every t : ℂ, the two functions ℂ⁴ → ℂ given by
   (x,y,v,w) ↦ v*x² + w*y³ and (x,y,v,w) ↦ v*x² + w*y³ + t*x*y²
   are intertwined by a homeomorphism e : ℂ⁴ ≃ₜ ℂ⁴ fixing zero:
   for every p : ℂ⁴, the second function at e p equals the first at p.
   The shear changes only v and w, with squared displacement in each
   coordinate bounded by ‖t‖² * ‖y‖. -/

namespace OMA.Counter259520

open OMA.S_mo_259520
open Filter Topology
open scoped BigOperators

noncomputable section

private def f (p : Ambient 4) : ℂ :=
  p 2 * p 0 ^ 2 + p 3 * p 1 ^ 3

private def g (t : ℂ) (p : Ambient 4) : ℂ :=
  f p + t * (p 0 * p 1 ^ 2)

private def den (x y : ℂ) : ℝ := ‖x ^ 2‖ ^ 2 + ‖y ^ 3‖ ^ 2

private def shift (x y c : ℂ) : ℂ :=
  x * y ^ 2 * star c / (den x y : ℂ)

private lemma den_nonneg (x y : ℂ) : 0 ≤ den x y := by
  unfold den
  positivity

private lemma shift_bound (x y c : ℂ) (hc : ‖c‖ ^ 2 ≤ den x y) :
    ‖shift x y c‖ ^ 2 ≤ ‖y‖ := by
  by_cases hd : den x y = 0
  · simp [shift, hd]
  have hdpos := lt_of_le_of_ne (den_nonneg x y) (Ne.symm hd)
  have hm : (‖x‖ * ‖y‖ ^ 2) ^ 2 ≤ den x y * ‖y‖ := by
    rw [den, norm_pow, norm_pow]
    calc
      (‖x‖ * ‖y‖ ^ 2) ^ 2 = (‖x‖ ^ 2 * ‖y‖ ^ 3) * ‖y‖ := by ring
      _ ≤ ((‖x‖ ^ 2) ^ 2 + (‖y‖ ^ 3) ^ 2) * ‖y‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 3),
          mul_nonneg (sq_nonneg ‖x‖) (pow_nonneg (norm_nonneg y) 3)]
  rw [shift, norm_div, norm_mul, norm_mul, norm_pow, norm_star,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (den_nonneg x y), div_pow]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hd)).2
  rw [mul_pow]
  calc
    (‖x‖ * ‖y‖ ^ 2) ^ 2 * ‖c‖ ^ 2 ≤
        (den x y * ‖y‖) * den x y :=
      mul_le_mul hm hc (sq_nonneg _) (mul_nonneg (den_nonneg _ _) (norm_nonneg _))
    _ = ‖y‖ * den x y ^ 2 := by ring

private lemma continuous_shift {c : Ambient 4 → ℂ} (hc : Continuous c)
    (hb : ∀ p : Ambient 4, ‖c p‖ ^ 2 ≤ den (p 0) (p 1)) :
    Continuous (fun p : Ambient 4 => shift (p 0) (p 1) (c p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hd : den (p 0) (p 1) = 0
  · have hy : p 1 = 0 := by
      have h0 : ‖p 1 ^ 3‖ = 0 := by
        unfold den at hd
        nlinarith [sq_nonneg ‖p 0 ^ 2‖, sq_nonneg ‖p 1 ^ 3‖]
      simpa using h0
    have hzero : shift (p 0) (p 1) (c p) = 0 := by simp [shift, hd]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcy : ContinuousAt (fun q : Ambient 4 => q 1) p :=
      (continuous_apply 1).continuousAt
    obtain ⟨δ, hδ, hbδ⟩ := Metric.continuousAt_iff.mp hcy (ε ^ 2) (by positivity)
    refine ⟨δ, hδ, fun {q} hq => ?_⟩
    have hq1 := hbδ hq
    change dist (q 1) (p 1) < ε ^ 2 at hq1
    rw [hy, dist_zero_right] at hq1
    rw [hzero, dist_zero_right]
    have hsq := (shift_bound (q 0) (q 1) (c q) (hb q)).trans_lt hq1
    nlinarith [norm_nonneg (shift (q 0) (q 1) (c q))]
  · have hdcont : Continuous (fun q : Ambient 4 => (den (q 0) (q 1) : ℂ)) := by
      unfold den
      fun_prop
    unfold shift
    exact (((continuous_apply 0).mul ((continuous_apply 1).pow 2)).mul
      hc.star).continuousAt.div hdcont.continuousAt (by exact_mod_cast hd)

private def shear (t : ℂ) (p : Ambient 4) : Ambient 4 :=
  ![p 0, p 1, p 2 + t * shift (p 0) (p 1) (p 0 ^ 2),
    p 3 + t * shift (p 0) (p 1) (p 1 ^ 3)]

private lemma continuous_shear (t : ℂ) : Continuous (shear t) := by
  have hx := continuous_shift ((continuous_apply (0 : Fin 4)).pow 2)
    (fun p => le_add_of_nonneg_right (sq_nonneg ‖p 1 ^ 3‖))
  have hy := continuous_shift ((continuous_apply (1 : Fin 4)).pow 3)
    (fun p => le_add_of_nonneg_left (sq_nonneg ‖p 0 ^ 2‖))
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact (continuous_apply 2).add (continuous_const.mul hx)
  · exact (continuous_apply 3).add (continuous_const.mul hy)

private lemma shear_inverse (t : ℂ) (p : Ambient 4) :
    shear (-t) (shear t p) = p := by
  ext i
  fin_cases i <;> simp [shear]

private def shearHomeo (t : ℂ) : Ambient 4 ≃ₜ Ambient 4 where
  toFun := shear t
  invFun := shear (-t)
  left_inv := shear_inverse t
  right_inv p := by simpa using shear_inverse (-t) p
  continuous_toFun := continuous_shear t
  continuous_invFun := continuous_shear (-t)

private lemma shifts_identity (x y : ℂ) :
    shift x y (x ^ 2) * x ^ 2 + shift x y (y ^ 3) * y ^ 3 = x * y ^ 2 := by
  by_cases hd : den x y = 0
  · have hx : x = 0 := by
      have h0 : ‖x ^ 2‖ = 0 := by
        unfold den at hd
        nlinarith [sq_nonneg ‖x ^ 2‖, sq_nonneg ‖y ^ 3‖]
      simpa using h0
    simp [hx, shift]
  have hd' : (den x y : ℂ) ≠ 0 := by exact_mod_cast hd
  have hconj (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    simpa [Complex.ofReal_pow] using (RCLike.conj_mul z)
  have hden : star (x ^ 2) * x ^ 2 + star (y ^ 3) * y ^ 3 = (den x y : ℂ) := by
    simp only [hconj, den, Complex.ofReal_add]
  calc
    _ = (x * y ^ 2 * (star (x ^ 2) * x ^ 2 + star (y ^ 3) * y ^ 3)) /
        (den x y : ℂ) := by unfold shift; ring
    _ = _ := by rw [hden, mul_div_cancel_right₀ _ hd']

private lemma shear_homeo (t : ℂ) :
    ∃ e : Ambient 4 ≃ₜ Ambient 4, e 0 = 0 ∧ ∀ p : Ambient 4, g t (e p) = f p := by
  refine ⟨shearHomeo (-t), ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [shearHomeo, shear, shift]
  · intro p
    change g t (shear (-t) p) = f p
    have hi := shifts_identity (p 0) (p 1)
    simp [g, f, shear]
    linear_combination -t * hi

private lemma embedded (t : ℂ) : EmbeddedHomeomorphic f (g t) := by
  obtain ⟨e, h0, he⟩ := shear_homeo t
  let u := Homeomorph.Set.univ (Ambient 4)
  refine ⟨Set.univ, Set.univ, trivial, trivial, u.trans (e.trans u.symm),
    isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact Subtype.ext h0
  · intro p
    change f p = 0 ↔ g t (e p) = 0
    rw [he]

private abbrev X (i : Fin 4) : Polynomial 4 := MvPolynomial.X i

private def K : Polynomial 4 := X 0 * X 2 + X 1 ^ 2
private def P : Polynomial 4 := X 0 ^ 2 * X 2
private def Q : Polynomial 4 := X 0 * K

private lemma X_irred (i : Fin 4) : Irreducible (X i) :=
  (MvPolynomial.X_prime (R := ℂ) (i := i)).irreducible

private lemma eval_zero_not_dvd {A B : Polynomial 4} (p : Ambient 4)
    (hA : MvPolynomial.eval p A = 0) (hB : MvPolynomial.eval p B ≠ 0) : ¬ A ∣ B := by
  rintro ⟨c, rfl⟩
  apply hB
  rw [map_mul, hA, zero_mul]

private lemma K_irred : Irreducible K := by
  unfold K
  apply MvPolynomial.irreducible_mul_X_add
  · exact MvPolynomial.X_ne_zero _
  · simp [X]
  · exact fun h => (by decide : (2 : Fin 4) ∉ ({1} : Finset (Fin 4)))
      (by simpa [X] using MvPolynomial.vars_pow (X 1) 2 h)
  · apply (X_irred 0).isRelPrime_iff_not_dvd.mpr
    exact eval_zero_not_dvd ![0, 1, 0, 0] (by simp [X]) (by simp [X])

private lemma pair_distinct {a b : Polynomial 4} (h : ¬ Associated a b) :
    ∀ i j : Fin 2, i ≠ j → ¬ Associated (![a, b] i) (![a, b] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact fun h' => h h'.symm
  · exact (hij rfl).elim

private def FP : TangentFactorization P where
  size := 2
  factor := ![X 0, X 2]
  exponent := ![2, 1]
  irreducible i := by fin_cases i <;> exact X_irred _
  distinct := pair_distinct (fun h => eval_zero_not_dvd ![0, 0, 1, 0]
    (by simp [X]) (by simp [X]) h.dvd)
  positive i := by fin_cases i <;> decide
  product := by simp [P, Fin.prod_univ_two]

private def FQ : TangentFactorization Q where
  size := 2
  factor := ![X 0, K]
  exponent := fun _ => 1
  irreducible i := by
    fin_cases i
    · exact X_irred _
    · exact K_irred
  distinct := pair_distinct (fun h => eval_zero_not_dvd ![0, 1, 0, 0]
    (by simp [X]) (by simp [K, X]) h.dvd)
  positive _ := by decide
  product := by simp [Q, Fin.prod_univ_two]

private lemma different_exponents :
    ¬ (∃ σ : Fin FP.size ≃ Fin FQ.size, ∀ i, FP.exponent i = FQ.exponent (σ i)) := by
  rintro ⟨σ, hσ⟩
  have h : (2 : ℕ) = 1 := hσ (0 : Fin 2)
  omega

private def D (i : Fin 4) (a : Ambient 4 → ℂ) (p : Ambient 4) : ℂ :=
  fderiv ℂ a p (Pi.single i 1)

private lemma D_analytic (i : Fin 4) {a : Ambient 4 → ℂ} {p : Ambient 4}
    (ha : AnalyticAt ℂ a p) : AnalyticAt ℂ (D i a) p := by
  let v : Ambient 4 := Pi.single i 1
  have hL : AnalyticAt ℂ (fun L : Ambient 4 →L[ℂ] ℂ => L v) (fderiv ℂ a p) :=
    (ContinuousLinearMap.apply ℂ ℂ v).analyticAt _
  exact hL.comp ha.fderiv

private lemma D_eventuallyEq (i : Fin 4) {a b : Ambient 4 → ℂ} {p : Ambient 4}
    (h : a =ᶠ[𝓝 p] b) : D i a =ᶠ[𝓝 p] D i b :=
  (h.fderiv (𝕜 := ℂ)).mono fun q hq =>
    congrArg (fun L : Ambient 4 →L[ℂ] ℂ => L (Pi.single i 1)) hq

private lemma D_mul {i : Fin 4} {a b : Ambient 4 → ℂ} {p : Ambient 4}
    (ha : DifferentiableAt ℂ a p) (hb : DifferentiableAt ℂ b p) :
    D i (fun q => a q * b q) p = D i a p * b p + a p * D i b p := by
  simp [D, fderiv_fun_mul ha hb, smul_eq_mul, mul_comm, add_comm]

private lemma D_add {i : Fin 4} {a b : Ambient 4 → ℂ} {p : Ambient 4}
    (ha : DifferentiableAt ℂ a p) (hb : DifferentiableAt ℂ b p) :
    D i (fun q => a q + b q) p = D i a p + D i b p := by
  simp [D, fderiv_fun_add ha hb]

private lemma D_pow {i : Fin 4} {a : Ambient 4 → ℂ} {p : Ambient 4}
    (n : ℕ) (ha : DifferentiableAt ℂ a p) :
    D i (fun q => a q ^ n) p = (n : ℂ) * a p ^ (n - 1) * D i a p := by
  simp [D, fderiv_fun_pow n ha, smul_eq_mul, nsmul_eq_mul]

private lemma D_coord (i j : Fin 4) (p : Ambient 4) :
    D i (fun q => q j) p = if j = i then 1 else 0 := by
  simp [D, (hasFDerivAt_apply (𝕜 := ℂ) j p).fderiv, Pi.single_apply]

private lemma D_const (i : Fin 4) (a : ℂ) (p : Ambient 4) :
    D i (fun _ => a) p = 0 := by simp [D]

private lemma D_g2 (t : ℂ) (p : Ambient 4) : D 2 (g t) p = p 0 ^ 2 := by
  unfold g f
  simp (disch := fun_prop) [D_add, D_mul, D_pow, D_coord, D_const]

private lemma D_g3 (t : ℂ) (p : Ambient 4) : D 3 (g t) p = p 1 ^ 3 := by
  unfold g f
  simp (disch := fun_prop) [D_add, D_mul, D_pow, D_coord, D_const]

private lemma D_xSq (p : Ambient 4) : D 0 (fun q => q 0 ^ 2) p = 2 * p 0 := by
  simp (disch := fun_prop) [D_pow, D_coord]

private lemma D_twoX (p : Ambient 4) : D 0 (fun q => 2 * q 0) p = 2 := by
  simp (disch := fun_prop) [D_mul, D_coord, D_const]

-- On the punctured y-axis h is nonzero. The first two equations force
-- a and its first x-derivative to vanish there. The second x-derivative
-- of the product then gives h times the second derivative of a equal to 2.
private lemma common_divisor {h a b : Ambient 4 → ℂ}
    (hh : AnalyticAt ℂ h 0) (ha : AnalyticAt ℂ a 0)
    (hx : (fun p : Ambient 4 => p 0 ^ 2) =ᶠ[𝓝 0] fun p => h p * a p)
    (hy : (fun p : Ambient 4 => p 1 ^ 3) =ᶠ[𝓝 0] fun p => h p * b p) :
    h 0 ≠ 0 := by
  have hx1 : (fun p : Ambient 4 => 2 * p 0) =ᶠ[𝓝 0]
      (fun p => D 0 h p * a p + h p * D 0 a p) := by
    filter_upwards [D_eventuallyEq 0 hx, hh.eventually_analyticAt, ha.eventually_analyticAt]
      with p hp hpH hpA
    simpa only [D_xSq, D_mul hpH.differentiableAt hpA.differentiableAt] using hp
  have hx2 : ∀ᶠ p in 𝓝 (0 : Ambient 4),
      (2 : ℂ) = D 0 (D 0 h) p * a p + D 0 h p * D 0 a p +
        (D 0 h p * D 0 a p + h p * D 0 (D 0 a) p) := by
    filter_upwards [D_eventuallyEq 0 hx1, hh.eventually_analyticAt, ha.eventually_analyticAt]
      with p hp hpH hpA
    have hH := hpH.differentiableAt
    have hA := hpA.differentiableAt
    have hDH := (D_analytic 0 hpH).differentiableAt
    have hDA := (D_analytic 0 hpA).differentiableAt
    have hDHa : DifferentiableAt ℂ (fun q => D 0 h q * a q) p := hDH.mul hA
    have hhDA : DifferentiableAt ℂ (fun q => h q * D 0 a q) p := hH.mul hDA
    rw [D_twoX, D_add hDHa hhDA, D_mul hDH hA, D_mul hH hDA] at hp
    exact hp
  let γ : ℂ → Ambient 4 := fun z => ![0, z, 0, 0]
  have hγ : Continuous γ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hγ0 : γ 0 = 0 := by
    ext i
    fin_cases i <;> simp [γ]
  have hγt : Tendsto γ (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    rw [← hγ0]
    exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have he : (fun z => h (γ z) * D 0 (D 0 a) (γ z)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun _ => 2) := by
    filter_upwards [hγt.eventually hx, hγt.eventually hx1, hγt.eventually hx2,
      hγt.eventually hy, hnz] with z hz0 hz1 hz2 hzy hz
    have hhz : h (γ z) ≠ 0 := by
      intro hh0
      have : z ^ 3 = 0 := by simpa [γ, hh0] using hzy
      exact (pow_ne_zero 3 hz) this
    have ha0 : a (γ z) = 0 := by
      have hp : h (γ z) * a (γ z) = 0 := by simpa [γ] using hz0.symm
      exact (mul_eq_zero.mp hp).resolve_left hhz
    have ha1 : D 0 a (γ z) = 0 := by
      have hp : h (γ z) * D 0 a (γ z) = 0 := by simpa [γ, ha0] using hz1.symm
      exact (mul_eq_zero.mp hp).resolve_left hhz
    simpa [ha0, ha1] using hz2.symm
  have hcont : ContinuousAt (fun p => h p * D 0 (D 0 a) p) 0 :=
    hh.continuousAt.mul (D_analytic 0 (D_analytic 0 ha)).continuousAt
  have hlim := tendsto_nhds_unique_of_eventuallyEq (hcont.tendsto.comp hγt)
    tendsto_const_nhds he
  intro hzero
  have hbad : (0 : ℂ) = 2 := by simpa [hzero] using hlim
  norm_num at hbad

private lemma reduced (t : ℂ) : IsReducedGerm (g t) := by
  intro h q hh hq he
  let r (i : Fin 4) (p : Ambient 4) := 2 * D i h p * q p + h p * D i q p
  have hra (i : Fin 4) : AnalyticAt ℂ (r i) 0 :=
    ((analyticAt_const.mul (D_analytic i hh)).mul hq).add (hh.mul (D_analytic i hq))
  have hdiv (i : Fin 4) : D i (g t) =ᶠ[𝓝 0] (fun p => h p * r i p) := by
    filter_upwards [D_eventuallyEq i he, hh.eventually_analyticAt, hq.eventually_analyticAt]
      with p hp hpH hpQ
    have hsq : DifferentiableAt ℂ (fun x => h x ^ 2) p := hpH.differentiableAt.pow 2
    rw [D_mul hsq hpQ.differentiableAt, D_pow 2 hpH.differentiableAt] at hp
    rw [hp]
    simp [r]
    ring
  apply common_divisor (b := r 3) hh (hra 2)
  · filter_upwards [hdiv 2] with p hp
    rwa [D_g2] at hp
  · filter_upwards [hdiv 3] with p hp
    rwa [D_g3] at hp

private def monoSeries {m : ℕ} (idx : Fin m → Fin 4) :
    FormalMultilinearSeries ℂ (Ambient 4) ℂ :=
  fun k => if h : k = m then h.symm ▸
    ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap
      (fun i => ContinuousLinearMap.proj (idx i))) else 0

private lemma monoSeries_same {m : ℕ} (idx : Fin m → Fin 4) (p : Ambient 4) :
    monoSeries idx m (fun _ => p) = ∏ i, p (idx i) := by
  simp [monoSeries]

private lemma monoSeries_ne {m k : ℕ} (idx : Fin m → Fin 4) (h : k ≠ m) :
    monoSeries idx k = 0 := by
  simp [monoSeries, h]

private lemma monoSeries_has {m : ℕ} (idx : Fin m → Fin 4) :
    HasFPowerSeriesAt (fun p : Ambient 4 => ∏ i, p (idx i)) (monoSeries idx) 0 := by
  refine ⟨⊤, ?_, WithTop.top_pos, ?_⟩
  · rw [(monoSeries idx).radius_eq_top_of_forall_image_add_eq_zero (m + 1)
      (fun n => monoSeries_ne idx (by omega))]
  · intro p _
    rw [zero_add, ← monoSeries_same idx p]
    exact hasSum_single m (fun k hk => by rw [monoSeries_ne idx hk]; rfl)

private abbrev seriesF : FormalMultilinearSeries ℂ (Ambient 4) ℂ :=
  monoSeries ![2, 0, 0] + monoSeries ![3, 1, 1, 1]

private abbrev seriesG : FormalMultilinearSeries ℂ (Ambient 4) ℂ :=
  seriesF + monoSeries ![0, 1, 1]

private lemma seriesF_has : HasFPowerSeriesAt f seriesF 0 := by
  convert (monoSeries_has ![2, 0, 0]).add (monoSeries_has ![3, 1, 1, 1]) using 1
  funext p
  simp [f, Fin.prod_univ_succ, pow_succ, mul_assoc]

private lemma seriesG_has : HasFPowerSeriesAt (g 1) seriesG 0 := by
  convert seriesF_has.add (monoSeries_has ![0, 1, 1]) using 1
  funext p
  simp [g, Fin.prod_univ_succ, pow_succ, mul_assoc]

private lemma f_initial : IsInitialForm f P := by
  refine ⟨3, seriesF, seriesF_has, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _)
  · exact (MvPolynomial.isHomogeneous_X_pow (R := ℂ) 0 2).mul
      (MvPolynomial.isHomogeneous_X ℂ 2)
  · intro k hk p
    simp [seriesF, monoSeries_ne _ (show k ≠ 3 by omega),
      monoSeries_ne _ (show k ≠ 4 by omega)]
  · intro p
    simp [seriesF, monoSeries_ne _ (by decide : (3 : ℕ) ≠ 4), monoSeries_same,
      P, X, Fin.prod_univ_succ, pow_succ, mul_assoc, mul_comm]

private lemma g_initial : IsInitialForm (g 1) Q := by
  refine ⟨3, seriesG, seriesG_has, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (MvPolynomial.X_ne_zero _) K_irred.ne_zero
  · exact (MvPolynomial.isHomogeneous_X ℂ 0).mul
      (((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2)).add
        (MvPolynomial.isHomogeneous_X_pow (R := ℂ) 1 2))
  · intro k hk p
    simp [seriesG, seriesF, monoSeries_ne _ (show k ≠ 3 by omega),
      monoSeries_ne _ (show k ≠ 4 by omega)]
  · intro p
    simp [seriesG, seriesF, monoSeries_ne _ (by decide : (3 : ℕ) ≠ 4), monoSeries_same,
      Q, K, X, Fin.prod_univ_succ, pow_succ]
    ring

end
end OMA.Counter259520

open OMA.Counter259520 OMA.S_mo_259520 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259520.main) := by
  intro h
  have hf : IsReducedGerm f := by
    rw [show f = g 0 by funext p; simp [g]]
    exact reduced 0
  exact different_exponents (h 4 (by decide) f (g 1) (by simp [f]) (by simp [g, f])
    hf (reduced 1) (embedded 1) P Q f_initial g_initial FP FQ)
