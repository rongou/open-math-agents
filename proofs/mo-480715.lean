import OMAStatements.S_mo_480715

/- Crux: For every compact Hausdorff topological group G with its Borel
   measurable space, every Haar probability measure μ on G, and every
   f : C(G, ℝ), if (∀ a b : G, f (a * b) = f (b * a)) and
   (∃ x : G, f x ≠ 0), then
   ∃ t : G, (∫ x : G, f x * f (x⁻¹ * t) ∂μ) ≠ 0. -/

open MeasureTheory Set Function
open scoped Topology

namespace OMA.Mo480715

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private theorem swapIntegrals (F : G → G → ℝ) (hF : Continuous (uncurry F)) :
    (∫ x, ∫ y, F x y ∂μ ∂μ) = ∫ y, ∫ x, F x y ∂μ ∂μ :=
  integral_integral_swap_of_hasCompactSupport hF (HasCompactSupport.of_compactSpace _)

private theorem squareIntegral_pos {g : G → ℝ} (hg : Continuous g) {x : G}
    (hx : g x ≠ 0) : 0 < ∫ y, (g y)^2 ∂μ :=
  (hg.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

private theorem convolution_ne_zero (f : C(G, ℝ))
    (hf : ∀ a b : G, f (a * b) = f (b * a)) (hn : ∃ x : G, f x ≠ 0) :
    ∃ t : G, (∫ x : G, f x * f (x⁻¹ * t) ∂μ) ≠ 0 := by
  let c (t : G) := ∫ x : G, f x * f (x⁻¹ * t) ∂μ
  let q (t : G) := ∫ x : G, f x * f (t⁻¹ * x) ∂μ
  change ∃ t : G, c t ≠ 0
  by_contra! hc
  have hq : Continuous q := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := univ) isCompact_univ
    · exact (show Continuous (fun p : G × G => f p.2 * f (p.1⁻¹ * p.2)) by fun_prop).continuousOn
    · simp
  have hshift (x z : G) : (∫ y, f (x * y) * f (y⁻¹ * z) ∂μ) = c (x * z) := by
    simpa [c, mul_inv_rev, mul_assoc] using
      (integral_mul_left_eq_self (μ := μ)
        (fun u : G => f u * f (u⁻¹ * (x * z))) x)
  have hz (x : G) : (∫ y, f (x * y) * q y ∂μ) = 0 := by
    calc
      _ = ∫ y, ∫ z, f z * (f (x * y) * f (y⁻¹ * z)) ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        change f (x * y) * (∫ z, f z * f (y⁻¹ * z) ∂μ) = _
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = ∫ z, ∫ y, f z * (f (x * y) * f (y⁻¹ * z)) ∂μ ∂μ :=
        swapIntegrals μ _ (by unfold uncurry; fun_prop)
      _ = ∫ z, f z * c (x * z) ∂μ := by
        simp_rw [integral_const_mul, hshift]
      _ = 0 := by simp [hc]
  have hqr (y : G) : (∫ x, f x * f (x * y) ∂μ) = q y := by
    calc
      _ = ∫ x, f (y * x) * f (y⁻¹ * (y * x)) ∂μ := by
        simp only [inv_mul_cancel_left]
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hf x y, mul_comm]
      _ = q y := integral_mul_left_eq_self (μ := μ) (fun z => f z * f (y⁻¹ * z)) y
  have hs : (∫ y, (q y)^2 ∂μ) = 0 := by
    calc
      _ = ∫ y, (∫ x, f x * f (x * y) ∂μ) * q y ∂μ := by
        simp_rw [hqr, pow_two]
      _ = ∫ y, ∫ x, f x * (f (x * y) * q y) ∂μ ∂μ := by
        simp_rw [← mul_assoc, integral_mul_const]
      _ = ∫ x, ∫ y, f x * (f (x * y) * q y) ∂μ ∂μ :=
        swapIntegrals μ _ (by unfold uncurry; fun_prop)
      _ = 0 := by simp_rw [integral_const_mul, hz, mul_zero, integral_zero]
  obtain ⟨x, hx⟩ := hn
  have hq1 : 0 < q 1 := by
    simpa [q, pow_two] using squareIntegral_pos μ f.continuous hx
  exact (ne_of_gt (squareIntegral_pos μ hq (ne_of_gt hq1))) hs

private theorem integral_inv_continuous (g : G → ℝ) (hg : Continuous g) :
    (∫ y, g y⁻¹ ∂μ) = ∫ x, g x ∂μ := by
  calc
    _ = ∫ x : G, (∫ y, g y⁻¹ ∂μ) ∂μ := by simp
    _ = ∫ x, ∫ y, g (y⁻¹ * x) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simpa [mul_inv_rev, mul_assoc] using
        (integral_mul_left_eq_self (μ := μ) (fun y => g (y⁻¹ * x)) x)
    _ = ∫ y, ∫ x, g (y⁻¹ * x) ∂μ ∂μ :=
      swapIntegrals μ _ (by unfold uncurry; fun_prop)
    _ = _ := by simp_rw [integral_mul_left_eq_self (μ := μ) g]; simp

private theorem integral_right_continuous (g : G → ℝ) (hg : Continuous g) (x : G) :
    (∫ a, g (a * x) ∂μ) = ∫ a, g a ∂μ := by
  calc
    _ = ∫ a, g (a⁻¹ * x) ∂μ :=
      (integral_inv_continuous μ (fun a => g (a * x)) (by fun_prop)).symm
    _ = ∫ a, g ((x * a)⁻¹ * x) ∂μ :=
      (integral_mul_left_eq_self (μ := μ) (fun a => g (a⁻¹ * x)) x).symm
    _ = ∫ a, g a⁻¹ ∂μ := by simp [mul_inv_rev, mul_assoc]
    _ = _ := integral_inv_continuous μ g hg

private def shiftedProduct (p : G → ℝ) (as : List G) (x : G) : ℝ :=
  (as.map (fun a => p (a * x))).prod

private theorem continuous_shiftedProduct {p : G → ℝ} (hp : Continuous p) (as : List G) :
    Continuous (shiftedProduct p as) := by
  induction as with
  | nil => exact continuous_const
  | cons a as ih =>
    exact (show Continuous (fun x => p (a * x)) by fun_prop).mul ih

private theorem cancelPadding {p : G → ℝ} (hp : Continuous p)
    (hp0 : (∫ x, p x ∂μ) ≠ 0) (w : G → ℝ) (hw : Continuous w) (n : ℕ)
    (hz : ∀ as : List G, as.length = n →
      (∫ x, w x * shiftedProduct p as x ∂μ) = 0) :
    (∫ x, w x ∂μ) = 0 := by
  induction n with
  | zero => simpa [shiftedProduct] using hz [] rfl
  | succ n ih =>
    apply ih
    intro as hlen
    let v (x : G) := w x * shiftedProduct p as x
    have hv : Continuous v := hw.mul (continuous_shiftedProduct hp as)
    have hza (a : G) : (∫ x, v x * p (a * x) ∂μ) = 0 := by
      simpa [v, shiftedProduct, mul_left_comm, mul_assoc, mul_comm]
        using hz (a :: as) (by simp [hlen])
    have hm : (∫ x, v x ∂μ) * (∫ x, p x ∂μ) = 0 := by
      calc
        _ = ∫ x, v x * (∫ a, p (a * x) ∂μ) ∂μ := by
          simp_rw [integral_right_continuous μ p hp, integral_mul_const]
        _ = ∫ x, ∫ a, v x * p (a * x) ∂μ ∂μ := by
          simp_rw [integral_const_mul]
        _ = ∫ a, ∫ x, v x * p (a * x) ∂μ ∂μ :=
          swapIntegrals μ _ (by unfold uncurry; fun_prop)
        _ = 0 := by simp [hza]
    exact (mul_eq_zero.mp hm).resolve_right hp0

private def pairKernel (f : C(G, ℝ)) (s x : G) : ℝ :=
  f x * f (x⁻¹ * s)

private theorem continuous_pairKernel (f : C(G, ℝ)) (s : G) :
    Continuous (pairKernel f s) := by
  unfold pairKernel
  fun_prop

private theorem kernel_translation (f h : C(G, ℝ)) (n : ℕ)
    (hI : ∀ pairs : List (G × G), pairs.length = n + 2 →
      (∫ x : G, (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod ∂μ) =
        h ((pairs.map (fun ab => ab.1 * ab.2)).prod))
    (t : G) (ht : (∫ x, pairKernel f t x ∂μ) ≠ 0) (s u x : G) :
    pairKernel f s x = pairKernel f s (u * x) := by
  let p := pairKernel f s
  have hp : Continuous p := continuous_pairKernel f s
  let w (x : G) := (p x)^2 - p x * p (u * x)
  have hw : Continuous w := by unfold w; fun_prop
  have hz : (∫ x, w x ∂μ) = 0 := by
    apply cancelPadding μ (continuous_pairKernel f t) ht w hw n
    intro as hlen
    let tail := as.map (fun a : G => (a, a⁻¹ * t))
    let v := shiftedProduct (pairKernel f t) as
    have hv (x : G) :
        (tail.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod = v x := by
      simp [tail, v, shiftedProduct, pairKernel, List.map_map, mul_inv_rev, mul_assoc, comp_def]
    have hs₁ := hI ((1, s) :: (1, s) :: tail) (by simp [tail, hlen])
    have hs₂ := hI ((1, s) :: (u, u⁻¹ * s) :: tail) (by simp [tail, hlen])
    have he₁ : (∫ x, (p x)^2 * v x ∂μ) =
        h (s * (s * (tail.map (fun ab => ab.1 * ab.2)).prod)) := by
      simpa [p, pow_two, pairKernel, hv, mul_assoc] using hs₁
    have he₂ : (∫ x, p x * p (u * x) * v x ∂μ) =
        h (s * (s * (tail.map (fun ab => ab.1 * ab.2)).prod)) := by
      simpa [p, pairKernel, hv, mul_assoc, mul_inv_rev] using hs₂
    change (∫ x, w x * v x ∂μ) = 0
    have hcv : Continuous v := continuous_shiftedProduct (continuous_pairKernel f t) as
    have hint (g : G → ℝ) (hg : Continuous g) : Integrable g μ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    simp only [w, sub_mul]
    rw [integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop)), he₁, he₂, sub_self]
  have hint (g : G → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have he : (∫ x, (p x)^2 ∂μ) = ∫ x, p x * p (u * x) ∂μ := by
    change (∫ x, (p x)^2 - p x * p (u * x) ∂μ) = 0 at hz
    rw [integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop))] at hz
    exact sub_eq_zero.mp hz
  have hsq : (∫ x, (p x - p (u * x))^2 ∂μ) = 0 := by
    calc
      _ = ∫ x, ((p x)^2 - 2 * (p x * p (u * x))) + (p (u * x))^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = 0 := by
        rw [integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
          integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop)),
          integral_const_mul, integral_mul_left_eq_self (μ := μ) (fun x => (p x)^2) u, he]
        ring
  change p x = p (u * x)
  by_contra hn
  have hpos := squareIntegral_pos μ (show Continuous (fun x => p x - p (u * x)) by fun_prop)
    (sub_ne_zero.mpr hn)
  exact (ne_of_gt hpos) hsq

private theorem integrand_formula (f : C(G, ℝ)) (χ : G →* ℝ)
    (hf : ∀ x, f x = f 1 * χ x) (pairs : List (G × G)) (x : G) :
    (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod =
      (f 1) ^ (2 * pairs.length) * χ ((pairs.map (fun ab => ab.1 * ab.2)).prod) := by
  have hp (a b : G) :
      f (a * x) * f (x⁻¹ * b) = (f 1)^2 * χ (a * b) := by
    calc
      _ = (f 1)^2 * (χ (a * x) * χ (x⁻¹ * b)) := by
        rw [hf (a * x), hf (x⁻¹ * b)]
        ring
      _ = _ := by rw [← map_mul, mul_assoc, mul_inv_cancel_left]
  induction pairs with
  | nil => simp
  | cons ab pairs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [hp, ih, Nat.mul_succ, pow_add]
    simp only [map_mul]
    ring

private theorem integral_formula (f : C(G, ℝ)) (χ : G →* ℝ)
    (hf : ∀ x, f x = f 1 * χ x) (pairs : List (G × G)) :
    (∫ x : G, (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod ∂μ) =
      (f 1) ^ (2 * pairs.length) * χ ((pairs.map (fun ab => ab.1 * ab.2)).prod) := by
  simp_rw [integrand_formula f χ hf pairs]
  simp

private theorem sign_of_continuous_hom (χ : G →* ℝ) (hχ : Continuous χ) (x : G) :
    χ x = 1 ∨ χ x = -1 := by
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set G).Nonempty from ⟨1, mem_univ _⟩) hχ.abs.continuousOn
  have hb (a : G) : |χ a| ≤ |χ m| := hm (mem_univ a)
  have hm1 : 1 ≤ |χ m| := by simpa using hb (1 : G)
  have hmm : |χ m| * |χ m| ≤ |χ m| := by simpa only [map_mul, abs_mul] using hb (m * m)
  have hmle : |χ m| ≤ 1 := by nlinarith
  have hle (a : G) : |χ a| ≤ 1 := (hb a).trans hmle
  have hprod : |χ x| * |χ x⁻¹| = 1 := by
    rw [← abs_mul, ← map_mul, mul_inv_cancel, map_one, abs_one]
  have hge := mul_le_mul_of_nonneg_left (hle x⁻¹) (abs_nonneg (χ x))
  rw [hprod, mul_one] at hge
  have he := le_antisymm (hle x) hge
  by_cases hx : 0 ≤ χ x
  · exact Or.inl (by simpa [abs_of_nonneg hx] using he)
  · rw [abs_of_neg (lt_of_not_ge hx)] at he
    exact Or.inr (by linarith)

end OMA.Mo480715

open OMA.Mo480715

theorem OMA.solution : type_of% @OMA.S_mo_480715.main := by
  intro G _ _ _ _ _ _ _ μ _ _ k hk f h
  constructor
  · rintro ⟨hf, hI⟩
    have hvalue (χ : G →* ℝ) (hχ : ∀ x, f x = f 1 * χ x) (z : G) :
        h z = (f 1) ^ (2 * k) * χ z := by
      let pairs : List (G × G) := (1, z) :: List.replicate (k - 1) (1, 1)
      have hlen : pairs.length = k := by simp [pairs]; omega
      have hprod : (pairs.map (fun ab => ab.1 * ab.2)).prod = z := by simp [pairs]
      calc
        h z = ∫ x : G, (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod ∂μ := by
          rw [hI pairs hlen, hprod]
        _ = _ := by simpa only [hlen, hprod] using integral_formula μ f χ hχ pairs
    by_cases hn : ∃ x : G, f x ≠ 0
    · obtain ⟨t, ht⟩ := convolution_ne_zero μ f hf hn
      have hk' : k - 2 + 2 = k := by omega
      have hm (a b : G) : f a * f b = f 1 * f (a * b) := by
        have he := kernel_translation μ f h (k - 2)
          (fun pairs hlen => hI pairs (hlen.trans hk')) t ht (a * b) a 1
        simpa [pairKernel] using he.symm
      have h1 : f 1 ≠ 0 := by
        intro h0
        obtain ⟨a, ha⟩ := hn
        apply mul_ne_zero ha ha
        simpa [h0] using hm a a
      let χ : G →* ℝ :=
        { toFun := fun x => f x / f 1
          map_one' := div_self h1
          map_mul' := by
            intro a b
            change f (a * b) / f 1 = (f a / f 1) * (f b / f 1)
            rw [div_mul_div_comm, hm a b, mul_div_mul_left _ _ h1] }
      have hχ : Continuous χ := f.continuous.div_const _
      have hform (x : G) : f x = f 1 * χ x := by
        change f x = f 1 * (f x / f 1)
        rw [mul_comm, div_mul_cancel₀ _ h1]
      exact ⟨χ, hχ, sign_of_continuous_hom χ hχ, hform, hvalue χ hform⟩
    · push_neg at hn
      let χ : G →* ℝ := 1
      have hform (x : G) : f x = f 1 * χ x := by rw [hn x, hn 1, zero_mul]
      exact ⟨χ, continuous_const, fun _ => Or.inl rfl, hform, hvalue χ hform⟩
  · rintro ⟨χ, _, _, hf, hh⟩
    constructor
    · intro a b
      rw [hf (a * b), hf (b * a), map_mul, map_mul, mul_comm (χ a) (χ b)]
    · intro pairs hlen
      rw [integral_formula μ f χ hf, hlen, hh]
