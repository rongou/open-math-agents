import OMAStatements.S_mo_287000

/-
Crux. For all a, b, c, d : MvPolynomial (Fin 2) ℝ with
  (c ^ 2 + d ^ 2) * b ^ 2 = (a ^ 2 - b ^ 2) * (2401 * b ^ 2 - a ^ 2),
and all p, q : Fin 2 → ℝ for which eval p b ≠ 0 and eval q b ≠ 0,
  (eval p a / eval p b) * (eval q a / eval q b) ≥ 0.
Restrict to the line from p to q, cancel the common polynomial factor of
the numerator and denominator, and use continuity and the intermediate
value theorem. The equation rules out a zero of either reduced polynomial.
-/

open Polynomial

private theorem poly_line_sign (a b c d : ℝ[X])
    (he : (c ^ 2 + d ^ 2) * b ^ 2 = (a ^ 2 - b ^ 2) * (2401 * b ^ 2 - a ^ 2))
    (hb0 : b.eval 0 ≠ 0) (hb1 : b.eval 1 ≠ 0) :
    0 ≤ (a.eval 0 / b.eval 0) * (a.eval 1 / b.eval 1) := by
  classical
  have hb : b ≠ 0 := by
    intro h
    simp [h] at hb0
  let g := GCDMonoid.gcd a b
  let A := a / g
  let B := b / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hb
  have ha' : g * A = a := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a b)
  have hb' : g * B = b := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a b)
  have hc : IsCoprime A B := isCoprime_div_gcd_div_gcd hb
  have hnormalize (r : ℝ) (hr : b.eval r ≠ 0) :
      a.eval r / b.eval r = A.eval r / B.eval r := by
    have hgr : g.eval r ≠ 0 := by
      intro hz
      apply hr
      rw [← hb', eval_mul, hz, zero_mul]
    rw [← ha', ← hb', eval_mul, eval_mul, mul_div_mul_left _ _ hgr]
  let S : Set ℝ := {r | 0 ≤ (A.eval r ^ 2 - B.eval r ^ 2) *
    (2401 * B.eval r ^ 2 - A.eval r ^ 2)}
  have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hd : Dense {r : ℝ | b.eval r ≠ 0} :=
    Set.Countable.dense_compl ℝ (b.finite_setOfPred_isRoot hb).countable
  have hsub : {r : ℝ | b.eval r ≠ 0} ⊆ S := by
    intro r hr
    change b.eval r ≠ 0 at hr
    have hvalue := congrArg (Polynomial.evalRingHom r) he
    simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, Polynomial.coe_evalRingHom] at hvalue
    have hnr : 0 ≤ ((a.eval r / b.eval r) ^ 2 - 1) *
        (2401 - (a.eval r / b.eval r) ^ 2) := by
      apply nonneg_of_mul_nonneg_left (b := b.eval r ^ 4) _ (by positivity)
      rw [show ((a.eval r / b.eval r) ^ 2 - 1) *
          (2401 - (a.eval r / b.eval r) ^ 2) * b.eval r ^ 4 =
          (a.eval r ^ 2 - b.eval r ^ 2) * (2401 * b.eval r ^ 2 - a.eval r ^ 2) by
        field_simp
        <;> ring, ← hvalue]
      positivity
    rw [hnormalize r hr] at hnr
    have hBr : B.eval r ≠ 0 := by
      intro hz
      apply hr
      rw [← hb', eval_mul, hz, mul_zero]
    change 0 ≤ (A.eval r ^ 2 - B.eval r ^ 2) * (2401 * B.eval r ^ 2 - A.eval r ^ 2)
    calc
      0 ≤ ((A.eval r / B.eval r) ^ 2 - 1) *
          (2401 - (A.eval r / B.eval r) ^ 2) * B.eval r ^ 4 :=
        mul_nonneg hnr (by positivity)
      _ = _ := by field_simp <;> ring
  have hall (r : ℝ) : r ∈ S :=
    (hS.closure_subset_iff.mpr hsub) (hd r)
  have hbne (r : ℝ) : B.eval r ≠ 0 := by
    intro h
    have ha : A.eval r ≠ 0 := by
      intro ha
      obtain ⟨u,v,huv⟩ := hc
      have hh := congrArg (Polynomial.evalRingHom r) huv
      simp [ha, h] at hh
    have hh := hall r
    change 0 ≤ (A.eval r ^ 2 - B.eval r ^ 2) *
      (2401 * B.eval r ^ 2 - A.eval r ^ 2) at hh
    rw [h] at hh
    have : 0 < A.eval r ^ 2 := by positivity
    apply not_lt_of_ge hh
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero, zero_sub]
    exact mul_neg_of_pos_of_neg this (neg_neg_of_pos this)
  have hane (r : ℝ) : A.eval r ≠ 0 := by
    intro h
    have hh := hall r
    change 0 ≤ (A.eval r ^ 2 - B.eval r ^ 2) *
      (2401 * B.eval r ^ 2 - A.eval r ^ 2) at hh
    rw [h] at hh
    have : 0 < B.eval r ^ 2 := by have := hbne r; positivity
    exact (not_lt_of_ge hh) (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_sub]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos ‹0 < B.eval r ^ 2›) (by positivity))
  rw [hnormalize 0 hb0, hnormalize 1 hb1]
  let f : ℝ → ℝ := fun r => A.eval r / B.eval r
  change 0 ≤ f 0 * f 1
  have hf : Continuous f := A.continuous.div B.continuous hbne
  have hfn (r : ℝ) : f r ≠ 0 := div_ne_zero (hane r) (hbne r)
  by_contra! h
  rcases mul_neg_iff.mp h with h | h
  · obtain ⟨r, -, hr⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h.2.le, h.1.le⟩)
    exact hfn r hr
  · obtain ⟨r, -, hr⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h.1.le, h.2.le⟩)
    exact hfn r hr

private theorem mv_line_sign (a b c d : MvPolynomial (Fin 2) ℝ)
    (he : (c ^ 2 + d ^ 2) * b ^ 2 = (a ^ 2 - b ^ 2) * (2401 * b ^ 2 - a ^ 2))
    (p q : Fin 2 → ℝ) (hp : MvPolynomial.eval p b ≠ 0) (hq : MvPolynomial.eval q b ≠ 0) :
    0 ≤ (MvPolynomial.eval p a / MvPolynomial.eval p b) *
      (MvPolynomial.eval q a / MvPolynomial.eval q b) := by
  let e : MvPolynomial (Fin 2) ℝ →+* ℝ[X] :=
    MvPolynomial.eval₂Hom C (fun i => C (p i) + X * C (q i - p i))
  have h0 : (evalRingHom (0 : ℝ)).comp e = MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e]
    · intro i
      simp [e]
  have h1 : (evalRingHom (1 : ℝ)).comp e = MvPolynomial.eval q := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e]
    · intro i
      simp [e]
  have H0 (P) : (e P).eval 0 = MvPolynomial.eval p P := DFunLike.congr_fun h0 P
  have H1 (P) : (e P).eval 1 = MvPolynomial.eval q P := DFunLike.congr_fun h1 P
  have h := congrArg e he
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat] at h
  simpa only [H0, H1] using poly_line_sign (e a) (e b) (e c) (e d) h
    (by rwa [H0]) (by rwa [H1])

noncomputable section

private abbrev P := MvPolynomial (Fin 2) ℝ
private abbrev F := FractionRing P
private abbrev inc : P →+* F := algebraMap P F
private abbrev A (b : P) := Localization.Away b

private theorem inc_inj : Function.Injective inc := IsFractionRing.injective P F

private theorem inc_ne {p : P} (hp : p ≠ 0) : inc p ≠ 0 := by
  simpa only [map_zero] using inc_inj.ne hp

private def toF (b : P) (hb : b ≠ 0) : A b →ₐ[ℝ] F :=
  IsLocalization.Away.liftAlgHom b
    (f := IsScalarTower.toAlgHom ℝ P F)
    (isUnit_iff_ne_zero.mpr (inc_ne hb))

private theorem toF_apply (b : P) (hb : b ≠ 0) (p : P) :
    toF b hb (algebraMap P (A b) p) = inc p :=
  IsLocalization.Away.lift_eq b (isUnit_iff_ne_zero.mpr (inc_ne hb)) p

private theorem toF_inj (b : P) (hb : b ≠ 0) : Function.Injective (toF b hb) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers b) (toF b hb).toRingHom).2
  intro x y
  change _ ↔ toF b hb (algebraMap P (A b) x) = toF b hb (algebraMap P (A b) y)
  rw [toF_apply, toF_apply, inc_inj.eq_iff]
  exact ⟨(fun h => inc_inj (by rw [← toF_apply b hb x, ← toF_apply b hb y, h])), congrArg _⟩

private def atPoint (b : P) (p : Fin 2 → ℝ) (hp : MvPolynomial.eval p b ≠ 0) :
    A b →ₐ[ℝ] ℝ :=
  IsLocalization.Away.liftAlgHom b (f := MvPolynomial.aeval p)
    (isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.aeval_def] using hp))

private theorem atPoint_apply (b : P) (p : Fin 2 → ℝ) (hp : MvPolynomial.eval p b ≠ 0)
    (a : P) : atPoint b p hp (algebraMap P (A b) a) = MvPolynomial.eval p a := by
  unfold atPoint
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  simp [MvPolynomial.aeval_def]

private def awayFrac (b p q : P) (hq : q ∣ b) : A b :=
  algebraMap P (A b) p *
    (↑((IsLocalization.Away.isUnit_of_dvd (S := A b) b hq).unit⁻¹) : A b)

private theorem map_awayFrac {K : Type*} [Field K] (b p q : P) (hq : q ∣ b)
    (f : A b →+* K) :
    f (awayFrac b p q hq) = f (algebraMap P (A b) p) / f (algebraMap P (A b) q) := by
  let u := (IsLocalization.Away.isUnit_of_dvd (S := A b) b hq).unit
  have hu : (u : A b) = algebraMap P (A b) q := IsUnit.unit_spec _
  have hqf : f (algebraMap P (A b) q) ≠ 0 :=
    (IsUnit.map f (IsLocalization.Away.isUnit_of_dvd (S := A b) b hq)).ne_zero
  apply (eq_div_iff hqf).2
  change f (algebraMap P (A b) p * (↑(u⁻¹) : A b)) * f (algebraMap P (A b) q) = _
  rw [← hu, ← map_mul, mul_assoc]
  simp

private theorem exists_local_lifts {ι : Type*} [Fintype ι] (w : ι → F)
    (r : P) (hr : r ≠ 0) :
    ∃ (b : P) (hb : b ≠ 0), r ∣ b ∧ ∃ v : ι → A b, ∀ j, toF b hb (v j) = w j := by
  classical
  choose p q hq hpq using fun j => IsFractionRing.div_surjective P (w j)
  let b := r * ∏ j, q j
  have hb : b ≠ 0 := mul_ne_zero hr (Finset.prod_ne_zero_iff.mpr fun j _ =>
    nonZeroDivisors.ne_zero (hq j))
  have hd (j : ι) : q j ∣ b :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q (Finset.mem_univ j)) r
  refine ⟨b, hb, dvd_mul_right _ _, fun j => awayFrac b (p j) (q j) (hd j), fun j => ?_⟩
  have h := map_awayFrac b (p j) (q j) (hd j) (toF b hb).toRingHom
  change toF b hb _ = toF b hb _ / toF b hb _ at h
  rw [h, toF_apply, toF_apply]
  exact hpq j

private theorem exists_eval_ne_zero_on (b : P) (hb : b ≠ 0) (s : Fin 2 → Set ℝ)
    (hs : ∀ i, (s i).Infinite) :
    ∃ p ∈ Set.pi Set.univ s, MvPolynomial.eval p b ≠ 0 := by
  by_contra! h
  exact hb (MvPolynomial.funext_set s hs (fun a ha => by simp [h a ha]))

private def denS : P := 1 + (MvPolynomial.X (0 : Fin 2)) ^ 2
private def denT : P := 1 + (MvPolynomial.X (1 : Fin 2)) ^ 2
private def chartDen : P := denS * denT

private theorem denS_dvd : denS ∣ chartDen := dvd_mul_right _ _
private theorem denT_dvd : denT ∣ chartDen := dvd_mul_left _ _

private theorem chartDen_at (p : Fin 2 → ℝ) : MvPolynomial.eval p chartDen ≠ 0 := by
  simp only [chartDen, denS, denT, map_mul, map_add, map_one, map_pow, MvPolynomial.eval_X]
  exact mul_ne_zero (by positivity) (by positivity)

private theorem chartDen_ne : chartDen ≠ 0 := by
  intro h
  exact chartDen_at 0 (by simp [h])

-- The last two coordinates rotate a vector of squared length surface x.
-- The arguments si and ti are the inverses of 1 + s^2 and 1 + t^2.
private def chart {R : Type*} [CommRing R] (s t si ti : R) : Fin 3 → R :=
  let w := 96 * s * si ^ 2
  let a := w * (5 - 35 * s ^ 2)
  let b := w * (32 * s)
  ![(1 + 49 * s ^ 2) * si, (a * (1 - t ^ 2) - 2 * b * t) * ti,
      (b * (1 - t ^ 2) + 2 * a * t) * ti]

private theorem map_chart {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    (s t si ti : R) (i : Fin 3) :
    e (chart s t si ti i) = chart (e s) (e t) (e si) (e ti) i := by
  fin_cases i <;> simp [chart, map_ofNat]

private def localChart : Fin 3 → A chartDen :=
  chart (algebraMap P _ (MvPolynomial.X 0)) (algebraMap P _ (MvPolynomial.X 1))
    (awayFrac chartDen 1 denS denS_dvd)
    (awayFrac chartDen 1 denT denT_dvd)

private def model : Fin 3 → F := toF chartDen chartDen_ne ∘ localChart

private def realChart (s t : ℝ) : Fin 3 → ℝ :=
  chart s t (1 / (1 + s ^ 2)) (1 / (1 + t ^ 2))

private theorem localChart_at (p : Fin 2 → ℝ) (i : Fin 3) :
    atPoint chartDen p (chartDen_at p) (localChart i) = realChart (p 0) (p 1) i := by
  unfold localChart realChart
  change (atPoint chartDen p (chartDen_at p)).toRingHom _ = _
  rw [map_chart, map_awayFrac, map_awayFrac]
  simp [atPoint_apply, denS, denT]

private abbrev vx : F := inc (MvPolynomial.X 0)
private abbrev vy : F := inc (MvPolynomial.X 1)

private theorem model_eq (i : Fin 3) :
    model i = chart vx vy (1 / (1 + vx ^ 2)) (1 / (1 + vy ^ 2)) i := by
  unfold model localChart
  change (toF chartDen chartDen_ne).toRingHom _ = _
  rw [map_chart, map_awayFrac, map_awayFrac]
  change chart (toF chartDen chartDen_ne (algebraMap P _ (MvPolynomial.X 0)))
    (toF chartDen chartDen_ne (algebraMap P _ (MvPolynomial.X 1)))
    (toF chartDen chartDen_ne (algebraMap P _ 1) /
      toF chartDen chartDen_ne (algebraMap P _ denS))
    (toF chartDen chartDen_ne (algebraMap P _ 1) /
      toF chartDen chartDen_ne (algebraMap P _ denT)) i = _
  simp [toF_apply, denS, denT]

private def surface {K : Type*} [CommRing K] (x : K) : K :=
  (x ^ 2 - 1) * (2401 - x ^ 2)

private theorem model_rel : model 1 ^ 2 + model 2 ^ 2 = surface (model 0) := by
  have hs : 1 + vx ^ 2 ≠ 0 := by
    have h : denS ≠ 0 := fun h => chartDen_ne (by simp [chartDen, h])
    simpa [denS] using inc_ne h
  have ht : 1 + vy ^ 2 ≠ 0 := by
    have h : denT ≠ 0 := fun h => chartDen_ne (by simp [chartDen, h])
    simpa [denT] using inc_ne h
  rw [model_eq, model_eq, model_eq]
  let ss : F := vx
  let tt : F := vy
  let w := 96 * ss * (1 / (1 + ss ^ 2)) ^ 2
  let a := w * (5 - 35 * ss ^ 2)
  let b := w * (32 * ss)
  change ((a * (1 - tt ^ 2) - 2 * b * tt) * (1 / (1 + tt ^ 2))) ^ 2 +
      ((b * (1 - tt ^ 2) + 2 * a * tt) * (1 / (1 + tt ^ 2))) ^ 2 =
    surface ((1 + 49 * ss ^ 2) * (1 / (1 + ss ^ 2)))
  have ht' : 1 + tt ^ 2 ≠ 0 := ht
  calc
    _ = a ^ 2 + b ^ 2 := by field_simp [ht']; ring
    _ = _ := by
      have hs' : 1 + ss ^ 2 ≠ 0 := hs
      dsimp [a, b, w, surface]
      field_simp [hs']
      ring

private theorem chart_hits (x y : ℝ) (hx : x ∈ Set.Ioo (25 : ℝ) 39)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ s t : ℝ, realChart s t 0 = x ∧ realChart s t 1 = y := by
  have hnd : 0 < 49 - x := by linarith [hx.2]
  let s := Real.sqrt ((x - 1) / (49 - x))
  have hs2 : s ^ 2 = (x - 1) / (49 - x) :=
    Real.sq_sqrt (div_nonneg (by linarith [hx.1]) hnd.le)
  have hsr : s ^ 2 * (49 - x) = x - 1 := (eq_div_iff hnd.ne').mp hs2
  have hsd : 0 < 1 + s ^ 2 := by positivity
  have hx' (t : ℝ) : realChart s t 0 = x := by
    simp only [realChart, chart, Matrix.cons_val_zero, mul_one_div]
    apply (div_eq_iff hsd.ne').2
    nlinarith [hsr]
  let b := 96 * s * (1 / (1 + s ^ 2)) ^ 2 * (32 * s)
  have hlow : 1 ≤ s ^ 2 := by
    by_contra! H
    have hh := mul_lt_mul_of_pos_right H hnd
    linarith [hx.1]
  have hhigh : s ^ 2 ≤ 4 := by
    by_contra! H
    have hh := mul_lt_mul_of_pos_right H hnd
    linarith [hx.2]
  have hb : 1 < b := by
    have hh : (1 + s ^ 2) ^ 2 ≤ (5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hsd.le (by linarith) _
    dsimp [b]
    rw [div_pow, one_pow, mul_one_div, div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  let f : ℝ → ℝ := fun t => realChart s t 1
  have hf : Continuous f := by
    change Continuous (fun t : ℝ =>
      (96 * s * (1 / (1 + s ^ 2)) ^ 2 * (5 - 35 * s ^ 2) * (1 - t ^ 2) - 2 * b * t) *
        (1 / (1 + t ^ 2)))
    apply Continuous.mul (by fun_prop)
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
  have hm : f (-1) = b := by
    simp [f, realChart, chart, b]
    ring
  have hp : f 1 = -b := by
    simp [f, realChart, chart, b]
    ring
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show y ∈ Set.Icc (f 1) (f (-1)) from by rw [hm, hp]; exact
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  exact ⟨s, t, hx' t, ht⟩

private theorem xy_independent (e : ℝ) (he : e = 1 ∨ e = -1) :
    AlgebraicIndependent ℝ ![algebraMap ℝ F e * model 0, model 1] := by
  apply algebraicIndependent_iff.2
  intro Q hQ
  let lc : Fin 2 → A chartDen :=
    ![algebraMap ℝ _ e * localChart 0, localChart 1]
  have hloc : MvPolynomial.aeval lc Q = 0 := by
    apply toF_inj chartDen chartDen_ne
    rw [map_zero, MvPolynomial.comp_aeval_apply]
    have h : (fun i => toF chartDen chartDen_ne (lc i)) =
        ![algebraMap ℝ F e * model 0, model 1] := by
      funext i
      fin_cases i <;> simp [lc, model]
    rwa [h]
  have atReal (s t : ℝ) :
      MvPolynomial.eval ![e * realChart s t 0, realChart s t 1] Q = 0 := by
    let p : Fin 2 → ℝ := ![s,t]
    let f := atPoint chartDen p (chartDen_at p)
    have h := congrArg f hloc
    rw [map_zero, MvPolynomial.comp_aeval_apply] at h
    rw [MvPolynomial.aeval_eq_eval] at h
    have H : (fun i => f (lc i)) = ![e * realChart s t 0, realChart s t 1] := by
      funext i
      fin_cases i <;> simp [lc, f, localChart_at, p]
    rwa [H] at h
  let sx := if e = 1 then Set.Ioo (25 : ℝ) 39 else Set.Ioo (-39 : ℝ) (-25)
  let sy := Set.Ioo (-1 : ℝ) 1
  apply MvPolynomial.funext_set ![sx,sy]
  · intro i
    fin_cases i
    · simp [sx]; split <;> exact Set.Ioo_infinite (by norm_num)
    · exact Set.Ioo_infinite (by norm_num)
  · intro p hp
    have hx : p 0 ∈ sx := hp 0 (Set.mem_univ _)
    have hy : p 1 ∈ sy := hp 1 (Set.mem_univ _)
    have hh : e * p 0 ∈ Set.Ioo (25 : ℝ) 39 := by
      rcases he with rfl | rfl
      · simpa [sx] using hx
      · norm_num [sx] at hx
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨s,t,hs,ht⟩ := chart_hits (e * p 0) (p 1) hh hy
    have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have hp' : ![e * realChart s t 0, realChart s t 1] = p := by
      funext i
      fin_cases i
      · simp [hs, ← mul_assoc, ee]
      · simpa using ht
    simpa [hp'] using atReal s t

private def surfacePoly : P := surface (MvPolynomial.X 0) - MvPolynomial.X 1 ^ 2
private def quad : F[X] := X ^ 2 - C (inc surfacePoly)

private theorem quad_irred : Irreducible quad := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · unfold quad
    rw [sub_eq_add_neg, ← map_neg, natDegree_X_pow_add_C]
    decide
  intro v hv
  have hh : v ^ 2 = inc surfacePoly := by
    simpa [Polynomial.IsRoot, quad, sub_eq_zero] using hv
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective P v
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [← hab, div_pow, div_eq_iff (pow_ne_zero 2 (inc_ne hb'))] at hh
  have he : a ^ 2 = surfacePoly * b ^ 2 := inc_inj (by simpa only [map_mul, map_pow] using hh)
  obtain ⟨p,hp,hpb⟩ := exists_eval_ne_zero_on b hb' ![Set.Ioo (-1 : ℝ) 1, Set.univ]
    (by intro i; fin_cases i
        · exact Set.Ioo_infinite (by norm_num)
        · exact Set.infinite_univ)
  have hx : p 0 ∈ Set.Ioo (-1 : ℝ) 1 := hp 0 (Set.mem_univ _)
  have hx' : p 0 ^ 2 < 1 := by
    have h := mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + p 0 by linarith [hx.1])
    nlinarith
  have hsurface : surface (p 0) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hx') (by linarith)
  have hval := congrArg (MvPolynomial.eval p) he
  simp only [map_mul, map_pow, surfacePoly, map_sub, MvPolynomial.eval_X, surface,
    map_one, map_ofNat] at hval hsurface
  have hh : 0 ≤ MvPolynomial.eval p a ^ 2 := sq_nonneg _
  rw [hval] at hh
  exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos
    (by nlinarith [sq_nonneg (p 1)]) (by positivity))

-- The function field of y^2 + z^2 = (x^2 - 1) * (2401 - x^2).
private abbrev D := AdjoinRoot quad

private instance : Fact (Irreducible quad) := ⟨quad_irred⟩

private abbrev dx : D := AdjoinRoot.of quad vx
private abbrev dy : D := AdjoinRoot.of quad vy
private abbrev dz : D := AdjoinRoot.root quad

private theorem D_rel : dy ^ 2 + dz ^ 2 = surface dx := by
  have h := AdjoinRoot.eval₂_root quad
  change (X ^ 2 - C (inc surfacePoly)).eval₂ (AdjoinRoot.of quad) dz = 0 at h
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  have hm : AdjoinRoot.of quad (inc surfacePoly) = surface dx - dy ^ 2 := by
    simp only [surfacePoly, surface, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [hm] at h
  linear_combination h

private def phi (e : ℝ) (he : e = 1 ∨ e = -1) : F →ₐ[ℝ] F :=
  IsFractionRing.liftAlgHom (xy_independent e he)

private theorem phi_x (e : ℝ) (he : e = 1 ∨ e = -1) :
    phi e he vx = algebraMap ℝ F e * model 0 := by
  change IsFractionRing.lift (xy_independent e he) (inc (MvPolynomial.X 0)) = _
  simp

private theorem phi_y (e : ℝ) (he : e = 1 ∨ e = -1) : phi e he vy = model 1 := by
  change IsFractionRing.lift (xy_independent e he) (inc (MvPolynomial.X 1)) = _
  simp

private theorem model_root (e : ℝ) (he : e = 1 ∨ e = -1) :
    quad.eval₂ (phi e he) (model 2) = 0 := by
  have h₀ : (phi e he) (inc surfacePoly) =
      surface (algebraMap ℝ F e * model 0) - model 1 ^ 2 := by
    simp only [surfacePoly, surface, map_mul, map_sub, map_pow, map_one, map_ofNat, phi_x, phi_y]
  have he₂ : (algebraMap ℝ F e) ^ 2 = 1 := by
    rcases he with rfl | rfl <;> simp
  change (X ^ 2 - C (inc surfacePoly)).eval₂ (phi e he).toRingHom (model 2) = 0
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [h₀]
  simp only [surface, mul_pow, he₂, one_mul]
  have h := model_rel
  unfold surface at h
  linear_combination h

private def embed (e : ℝ) (he : e = 1 ∨ e = -1) : D →ₐ[ℝ] F :=
  AdjoinRoot.liftAlgHom quad (phi e he) (model 2) (model_root e he)

private theorem embed_x (e : ℝ) (he : e = 1 ∨ e = -1) :
    embed e he dx = algebraMap ℝ F e * model 0 := by
  simp [embed, phi_x]

private theorem exists_common_fracs {ι : Type*} [Fintype ι] (w : ι → F) :
    ∃ (b : P) (_ : b ≠ 0) (a : ι → P), ∀ j, inc (a j) / inc b = w j := by
  classical
  choose p q hq hpq using fun i => IsFractionRing.div_surjective P (w i)
  let b := ∏ i, q i
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (hq j)
  have hd (j : ι) : q j ∣ b := Finset.dvd_prod_of_mem q (Finset.mem_univ j)
  choose c hc using hd
  refine ⟨b, hb, fun j => p j * c j, fun j => ?_⟩
  have hc' : c j ≠ 0 := by
    intro hz
    exact hb (by rw [hc j, hz, mul_zero])
  calc
    _ = inc (p j) / inc (q j) := by rw [hc j, map_mul, map_mul, mul_div_mul_right _ _ (inc_ne hc')]
    _ = _ := hpq j

private theorem model_x_eq : (1 + vx ^ 2) * model 0 = 1 + 49 * vx ^ 2 := by
  have hs : 1 + vx ^ 2 ≠ 0 := by
    have h : denS ≠ 0 := fun h => chartDen_ne (by simp [chartDen, h])
    simpa [denS] using inc_ne h
  rw [model_eq]
  change (1 + vx ^ 2) * ((1 + 49 * vx ^ 2) * (1 / (1 + vx ^ 2))) = _
  field_simp

private theorem frac_endpoint (f : F →ₐ[ℝ] F) (x : F) (a b : P) (hb : b ≠ 0)
    (hx : inc a / inc b = x) (e : ℝ)
    (he : f x = algebraMap ℝ F e * model 0) :
    ∃ p : Fin 2 → ℝ, MvPolynomial.eval p b ≠ 0 ∧
      ∃ r : ℝ, 0 < r ∧ MvPolynomial.eval p a / MvPolynomial.eval p b = e * r := by
  let w : Fin 4 → F := ![f vx, f vy, (f (inc b))⁻¹, model 0]
  obtain ⟨d,hd,-,v,hv⟩ := exists_local_lifts w 1 one_ne_zero
  obtain ⟨p,-,hp⟩ := exists_eval_ne_zero_on d hd (fun _ => Set.univ)
    (fun _ => Set.infinite_univ)
  let i := toF d hd
  let j := atPoint d p hp
  let args : Fin 2 → A d := ![v 0,v 1]
  have haeval (Q : P) : i (MvPolynomial.aeval args Q) = f (inc Q) := by
    have H : i.comp (MvPolynomial.aeval args) =
        f.comp (IsScalarTower.toAlgHom ℝ P F) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      fin_cases k
      · exact hv 0
      · exact hv 1
    exact AlgHom.congr_fun H Q
  have hv₂ : i (v 2) = (f (inc b))⁻¹ := hv 2
  have hv₃ : i (v 3) = model 0 := hv 3
  have hprod : MvPolynomial.aeval args b * v 2 = 1 := by
    apply toF_inj d hd
    change i _ = i _
    rw [map_mul, map_one, haeval, hv₂, mul_inv_cancel₀ ((_root_.map_ne_zero f).2 (inc_ne hb))]
  have hnum : MvPolynomial.aeval args a =
      algebraMap ℝ (A d) e * v 3 * MvPolynomial.aeval args b := by
    apply toF_inj d hd
    change i _ = i _
    rw [map_mul, map_mul, haeval, haeval, AlgHom.commutes, hv₃, ← he, ← hx, map_div₀]
    exact (div_mul_cancel₀ _ ((_root_.map_ne_zero f).2 (inc_ne hb))).symm
  have hs : (1 + (algebraMap P (A d) (MvPolynomial.X 0)) ^ 2) * v 3 =
      1 + 49 * (algebraMap P (A d) (MvPolynomial.X 0)) ^ 2 := by
    apply toF_inj d hd
    change i _ = i _
    simp only [map_add, map_mul, map_one, map_pow, map_ofNat, i, toF_apply, hv₃]
    exact model_x_eq
  let p' : Fin 2 → ℝ := fun k => j (args k)
  have hj (Q : P) : j (MvPolynomial.aeval args Q) = MvPolynomial.eval p' Q := by
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  have hden : MvPolynomial.eval p' b ≠ 0 := by
    intro hz
    have h := congrArg j hprod
    rw [map_mul, map_one, hj, hz, zero_mul] at h
    exact zero_ne_one h
  refine ⟨p', hden, j (v 3), ?_, ?_⟩
  · have h := congrArg j hs
    simp only [map_mul, map_add, map_one, map_pow, map_ofNat, j, atPoint_apply,
      MvPolynomial.eval_X] at h
    apply pos_of_mul_pos_right ?_ (by positivity : 0 ≤ 1 + p 0 ^ 2)
    change 0 < (1 + p 0 ^ 2) * j (v 3)
    rw [h]
    positivity
  · apply (div_eq_iff hden).2
    have h := congrArg j hnum
    simpa only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hj] using h

-- The two embeddings specialize the same rational expression to opposite signs.
private theorem D_not_rational (g : F ≃ₐ[ℝ] D) : False := by
  let w : Fin 3 → F := ![g.symm dx,g.symm dy,g.symm dz]
  obtain ⟨b,hb,a,ha⟩ := exists_common_fracs w
  have hx : inc (a 0) / inc b = g.symm dx := ha 0
  have hy : inc (a 1) / inc b = g.symm dy := ha 1
  have hz : inc (a 2) / inc b = g.symm dz := ha 2
  have hrel : (inc (a 1) / inc b) ^ 2 + (inc (a 2) / inc b) ^ 2 =
      surface (inc (a 0) / inc b) := by
    rw [hx, hy, hz]
    simpa only [surface, map_add, map_pow, map_sub, map_one, map_mul, map_ofNat] using
      congrArg g.symm D_rel
  have hpoly : (a 1 ^ 2 + a 2 ^ 2) * b ^ 2 =
      (a 0 ^ 2 - b ^ 2) * (2401 * b ^ 2 - a 0 ^ 2) := by
    apply inc_inj
    simp only [map_mul, map_add, map_pow, map_sub, map_ofNat]
    unfold surface at hrel
    have hne := inc_ne hb
    field_simp [hne] at hrel
    linear_combination hrel
  let fpos := (embed 1 (Or.inl rfl)).comp g.toAlgHom
  let fneg := (embed (-1) (Or.inr rfl)).comp g.toAlgHom
  have hepos : fpos (g.symm dx) = algebraMap ℝ F 1 * model 0 := by simp [fpos, embed_x]
  have heneg : fneg (g.symm dx) = algebraMap ℝ F (-1) * model 0 := by simp [fneg, embed_x]
  obtain ⟨p,hp,r,hr,hpr⟩ := frac_endpoint fpos (g.symm dx) (a 0) b hb hx 1 hepos
  obtain ⟨q,hq,s,hs,hqs⟩ := frac_endpoint fneg (g.symm dx) (a 0) b hb hx (-1) heneg
  have h := mv_line_sign (a 0) b (a 1) (a 2) hpoly p q hp hq
  rw [hpr, hqs, one_mul, neg_one_mul] at h
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hr (neg_neg_of_pos hs))

private theorem fraction_trdeg (K : Type*) [Field K] :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin 2) K)) = 2 := by
  let P' := MvPolynomial (Fin 2) K
  let F' := FractionRing P'
  letI : Algebra.IsAlgebraic P' F' := IsLocalization.isAlgebraic _ (nonZeroDivisors P')
  have h := (IsTranscendenceBasis.mvPolynomial (Fin 2) K).algebraMap_comp (A := F')
  simpa using h.lift_cardinalMk_eq_trdeg.symm

private theorem generated_is_rational (K : Type*) [Field K]
    {E : Type*} [Field E] [Algebra K E] (L : IntermediateField K E)
    (htr : Algebra.trdeg K L = 2) (h : Fin 2 → E)
    (hL : L = IntermediateField.adjoin K (Set.range h)) :
    Nonempty (FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] L) := by
  let v : Fin 2 → L := fun j => ⟨h j, hL ▸ IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have ht : IntermediateField.adjoin K (Set.range v) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    change IntermediateField.adjoin K (Set.range h) = _
    rw [← hL]
    ext x
    simp [IntermediateField.mem_map]
  let J := Algebra.adjoin K (Set.range v)
  letI : Algebra.IsAlgebraic J L := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin K (Set.range v) := by rw [ht]; trivial
    obtain ⟨a,ha,b,hb,hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    let a' : J := ⟨a,ha⟩
    let b' : J := ⟨b,hb⟩
    have he : z = algebraMap J L a' / algebraMap J L b' := hab
    rw [he]
    by_cases hb' : b' = 0
    · rw [hb', map_zero, div_zero]
      exact isAlgebraic_zero
    · refine ⟨C b' * X - C a', ?_, ?_⟩
      · intro hh
        have hc := congrArg (fun p : J[X] => p.coeff 1) hh
        exact hb' (by simpa using hc)
      · have hb'' : algebraMap J L b' ≠ 0 := fun h => hb' (Subtype.ext h)
        simp only [aeval_def, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
        rw [mul_comm, div_mul_cancel₀ _ hb'', sub_self]
  have hind : AlgebraicIndependent K v :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K v (by simp [htr])).1
  have hinj := algebraicIndependent_iff_injective_aeval.mp hind
  let f : FractionRing (MvPolynomial (Fin 2) K) →ₐ[K] L := IsFractionRing.liftAlgHom hinj
  have hf : f.fieldRange = ⊤ :=
    (IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hinj (MvPolynomial.aeval_range v)).trans ht
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, AlgHom.fieldRange_eq_top.mp hf⟩⟩

universe u

-- Transport the real counterexample to the universe of the pinned statement.
private theorem lifted_disproof : ¬ (type_of% @OMA.S_mo_287000.main.{u}) := by
  intro H
  let K := ULift.{u} ℝ
  let eK : ℝ ≃+* K := ULift.ringEquiv.symm
  let P' := MvPolynomial (Fin 2) K
  let F' := FractionRing P'
  let eP : P ≃+* P' := MvPolynomial.mapEquiv (Fin 2) eK
  let eF : F ≃+* F' := IsFractionRing.ringEquivOfRingEquiv eP
  have eF_scalar (r : ℝ) : eF (algebraMap ℝ F r) = algebraMap K F' (eK r) := by
    change eF (inc (MvPolynomial.C r)) = algebraMap P' F' (MvPolynomial.C (eK r))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    apply congrArg (algebraMap P' F')
    change MvPolynomial.map eK.toRingHom (MvPolynomial.C r) = _
    exact MvPolynomial.map_C _ _
  let f := embed 1 (Or.inl rfl)
  let j : D →+* F' := eF.toRingHom.comp f.toRingHom
  have hj (r : ℝ) : j (algebraMap ℝ D r) = algebraMap K F' (eK r) := by
    change eF (f (algebraMap ℝ D r)) = _
    rw [AlgHom.commutes, eF_scalar]
  let L : IntermediateField K F' :=
    { j.fieldRange with
      algebraMap_mem' := fun r => ⟨algebraMap ℝ D (eK.symm r), by rw [hj, eK.apply_symm_apply]⟩ }
  let jj : D →+* L := j.codRestrict L.toSubring (fun r => ⟨r,rfl⟩)
  let je : D ≃+* L := RingEquiv.ofBijective jj
    ⟨fun x y h => j.injective (congrArg Subtype.val h),
      by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩⟩
  have hje (r : ℝ) : je (algebraMap ℝ D r) = algebraMap K L (eK r) := Subtype.ext (hj r)
  have hcomp : (algebraMap K L).comp eK.toRingHom =
      je.toRingHom.comp (algebraMap ℝ D) := RingHom.ext fun r => (hje r).symm
  have hind : AlgebraicIndependent ℝ ![dx,dy] := by
    have hh := (MvPolynomial.algebraicIndependent_X (Fin 2) ℝ).map
      (f := IsScalarTower.toAlgHom ℝ P F) inc_inj.injOn
    have hh' := hh.map (f := IsScalarTower.toAlgHom ℝ F D) (FaithfulSMul.algebraMap_injective F D).injOn
    convert hh' using 1
    funext i
    fin_cases i <;> rfl
  have hind' := hind.ringHom_of_comp_eq eK je eK.surjective je.injective hcomp
  have hlo := hind'.lift_cardinalMk_le_trdeg
  have hhi := trdeg_le_of_injective L.val L.val.injective
  have htr : Algebra.trdeg K L = 2 := le_antisymm (hhi.trans_eq (fraction_trdeg K)) (by simpa using hlo)
  obtain ⟨h,hh⟩ := H K 2 2 (by decide) (by decide) (by decide) L htr
  obtain ⟨g⟩ := generated_is_rational K L htr h hh
  let g' : F ≃+* D := (eF.trans g.toRingEquiv).trans je.symm
  have hg' (r : ℝ) : g' (algebraMap ℝ F r) = algebraMap ℝ D r := by
    apply je.injective
    change je (je.symm (g (eF (algebraMap ℝ F r)))) = _
    rw [je.apply_symm_apply, eF_scalar, AlgEquiv.commutes, hje]
  exact D_not_rational (AlgEquiv.ofRingEquiv hg')

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287000.main) := lifted_disproof
