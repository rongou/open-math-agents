import OMAStatements.S_mo_485657

/- Crux: For every universe u, every Z : ℂ → ℂ, and every z : ℂ,
   IsArithmeticZeta (ULift.{u} (ZMod 2)) Z → meromorphicOrderAt Z z ≤ 0.
   The Euler product has one factor. The reciprocal of that factor times Z
   agrees with one on a punctured neighborhood of every z. -/

open OMA.S_mo_485657 Filter Set
open scoped Topology BigOperators

universe u

private abbrev CounterexampleField := ULift.{u} (ZMod 2)

private theorem closedPoint_eq_bot (P : ClosedPoint CounterexampleField) : P.val = ⊥ :=
  (Ideal.eq_bot_or_top P.val).resolve_right P.property.ne_top

private theorem residueSize_two (P : ClosedPoint CounterexampleField) : residueSize P = 2 := by
  unfold residueSize
  rw [closedPoint_eq_bot P, Nat.card_congr (RingEquiv.quotientBot _).toEquiv]
  exact (Nat.card_ulift (ZMod 2)).trans (Nat.card_zmod 2)

private theorem factorial_eq_one (n : ℕ) : bhargavaFactorial CounterexampleField n = 1 := by
  classical
  have h : factorialIdeal CounterexampleField n = 1 := by
    simp only [factorialIdeal, closedPoint_eq_bot, if_true, finprod_one]
  rw [bhargavaFactorial, h, Ideal.one_eq_top]
  exact Nat.card_unique

private theorem coefficient_nonneg (n : ℕ) : 0 ≤ dirichletCoefficient CounterexampleField n := by
  classical
  unfold dirichletCoefficient
  apply finsum_nonneg
  intro P
  apply Finset.sum_nonneg
  intro k _
  split
  · rw [residueSize_two]
    exact Real.log_nonneg (by norm_num)
  · exact le_rfl

private theorem arithmeticZeta_order_nonpos (Z : ℂ → ℂ)
    (hZ : IsArithmeticZeta CounterexampleField Z) (z : ℂ) : meromorphicOrderAt Z z ≤ 0 := by
  classical
  letI : Unique (ClosedPoint CounterexampleField) :=
    ⟨⟨⟨⊥, Ideal.bot_isMaximal⟩⟩, fun P => Subtype.ext (closedPoint_eq_bot P)⟩
  let g : ℂ → ℂ := fun s => 1 - (2 : ℂ) ^ (-s)
  have hprod (s : ℂ) (hs : 1 < s.re) : Z s = (g s)⁻¹ := by
    have hp := (hZ.2 s hs).unique (hasProd_unique
      (fun P : ClosedPoint CounterexampleField => (1 - (residueSize P : ℂ) ^ (-s))⁻¹))
    simpa only [residueSize_two, Nat.cast_ofNat, g] using hp
  have hg (s : ℂ) : AnalyticAt ℂ g s := by
    simp only [g, Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  let F : ℂ → ℂ := fun s => Z s * g s - 1
  have hF : MeromorphicOn F univ := by
    intro s _
    exact ((hZ.1 s).mul (hg s).meromorphicAt).sub (by fun_prop)
  have htwo : g 2 ≠ 0 := by
    dsimp [g]
    rw [Complex.cpow_neg, Complex.cpow_two]
    norm_num
  have hFtwo : meromorphicOrderAt F (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply (nhdsWithin_le_nhds : 𝓝[≠] (2 : ℂ) ≤ 𝓝 2)
    have hre : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).eventually_mem (by norm_num)
    have hne : ∀ᶠ s : ℂ in 𝓝 2, g s ≠ 0 :=
      (hg 2).continuousAt.eventually_ne htwo
    filter_upwards [hre, hne] with s hs hgs
    simp [F, hprod s hs, hgs]
  have hFz : meromorphicOrderAt F z = ⊤ := by
    by_contra hz
    exact (hF.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ z) (mem_univ (2 : ℂ)) hz) hFtwo
  have heq : (fun s => Z s * g s) =ᶠ[𝓝[≠] z] (fun _ => (1 : ℂ)) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hFz] with s hs
    exact sub_eq_zero.mp hs
  have horder : meromorphicOrderAt Z z + meromorphicOrderAt g z = 0 := by
    have he := meromorphicOrderAt_congr heq
    rw [fun_meromorphicOrderAt_mul (hZ.1 z) (hg z).meromorphicAt] at he
    simpa [meromorphicOrderAt_const] using he
  calc
    meromorphicOrderAt Z z = meromorphicOrderAt Z z + 0 := (add_zero _).symm
    _ ≤ meromorphicOrderAt Z z + meromorphicOrderAt g z :=
      add_le_add le_rfl (hg z).meromorphicOrderAt_nonneg
    _ = 0 := horder

private theorem zeros_eq_zero (Z : ℂ → ℂ) (hZ : IsArithmeticZeta CounterexampleField Z)
    (n : ℕ) (T : ℝ) : zerosUpTo Z n T = 0 := by
  classical
  have h (z : ℂ) : ¬ 0 < (meromorphicOrderAt Z z).untopD 0 := by
    have hle := arithmeticZeta_order_nonpos Z hZ z
    cases horder : meromorphicOrderAt Z z with
    | top => simp
    | coe k =>
      have hk : k ≤ 0 := by simpa [horder] using hle
      simpa using not_lt.mpr hk
  simp [zerosUpTo, h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485657.main) := by
  intro h
  let D := CounterexampleField
  obtain ⟨Z, S, γD, CD, hZ, hS, hlimit⟩ := h D
  have hS0 (n : ℕ) (hn : 0 < n) : S n = 0 := by
    apply tendsto_nhds_unique (hS n hn)
    rw [show zerosUpTo Z n = fun _ => 0 from funext (zeros_eq_zero Z hZ n)]
    exact tendsto_const_nhds
  have hrank : rankDifference D = 0 := by
    letI : Subsingleton Dˣ :=
      (Units.mapEquiv (ULift.ringEquiv : D ≃+* ZMod 2).toMulEquiv).injective.subsingleton
    simp [rankDifference, rank_subsingleton']
  let a : ℝ := -(1 + γD - Real.eulerMascheroniConstant)
  let exponent : ℕ → ℝ := fun n =>
    -((n : ℝ) * Real.log n + a * n + (dirichletCoefficient D n + CD) / 2)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hexponent : Tendsto exponent atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [hlog.eventually_ge_atTop (1 - a), hcast.eventually_ge_atTop (-b - CD / 2)]
      with n hlogn hn
    have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ Real.log n + a - 1 by linarith)
    have hcoeff : 0 ≤ dirichletCoefficient D n := coefficient_nonneg n
    dsimp [exponent]
    linarith
  have hnorm := hlimit.norm
  have hnorm0 : Tendsto (fun n : ℕ => Real.exp (exponent n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexponent
  have hnorm1 : Tendsto (fun n : ℕ => Real.exp (exponent n)) atTop (𝓝 1) := by
    rw [← norm_one (α := ℂ)]
    apply hnorm.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log n) := by
      rw [Real.exp_nat_mul, Real.exp_log hnR]
    have hfac : bhargavaFactorial D n = 1 := factorial_eq_one n
    simp only [hfac, hrank, Real.rpow_zero, Complex.ofReal_one, one_mul,
      hS0 n hn, sub_zero, Nat.cast_one, norm_div, norm_one, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_exp, Complex.ofReal_re]
    rw [hpow, ← Real.exp_add, one_div, ← Real.exp_neg]
    congr 1
    dsimp [exponent, a]
    ring
  exact zero_ne_one (tendsto_nhds_unique hnorm0 hnorm1)
