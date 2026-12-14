import OMAStatements.S_mo_284928
import Mathlib

-- Problem: mo-284928
-- Upstream: https://mathoverflow.net/questions/284928
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_284928

open Set S_mo_284928

private theorem abs_rpow_sub {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |x ^ a - y ^ a| ≤ |x - y| ^ a := by
  have ordered {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) :
      |u ^ a - v ^ a| ≤ |u - v| ^ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv h ha)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    have he := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hv ha ha'
    rw [sub_add_cancel] at he
    linarith
  rcases le_total y x with h | h
  · exact ordered hy h
  · rw [abs_sub_comm (x ^ a), abs_sub_comm x]
    exact ordered hx h

private noncomputable def driver (a t : ℝ) : ℝ := 1 + (max (t - 1) 0) ^ a

private noncomputable def integrand (z : ℝ) : ℝ := min 1 ((max (1 - z) 0) ^ (1 / 2 : ℝ))

private theorem driver_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (s t : ℝ) :
    |driver a t - driver a s| ≤ |t - s| ^ a := by
  unfold driver
  rw [add_sub_add_left_eq_sub]
  refine (abs_rpow_sub ha ha' (le_max_right _ _) (le_max_right _ _)).trans ?_
  apply Real.rpow_le_rpow (abs_nonneg _) _ ha
  simpa only [sub_sub_sub_cancel_right] using
    (abs_max_sub_max_le_abs (c := (0 : ℝ)) (t - 1) (s - 1))

private theorem integrand_holder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    Holder β univ integrand := by
  refine ⟨1, zero_le_one, ?_⟩
  intro s _ t _
  rw [one_mul]
  have hnonneg (z : ℝ) : 0 ≤ integrand z :=
    le_min zero_le_one (Real.rpow_nonneg (le_max_right _ _) _)
  have hbounded (z : ℝ) : integrand z ≤ 1 := min_le_left _ _
  by_cases h : |t - s| ≤ 1
  · have hs : |integrand t - integrand s| ≤ |t - s| ^ (1 / 2 : ℝ) := by
      unfold integrand
      calc
        _ ≤ |(max (1 - t) 0) ^ (1 / 2 : ℝ) - (max (1 - s) 0) ^ (1 / 2 : ℝ)| := by
          simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] using
            (abs_min_sub_min_le_max (1 : ℝ) ((max (1 - t) 0) ^ (1 / 2 : ℝ))
              1 ((max (1 - s) 0) ^ (1 / 2 : ℝ)))
        _ ≤ |max (1 - t) 0 - max (1 - s) 0| ^ (1 / 2 : ℝ) :=
          abs_rpow_sub (by norm_num) (by norm_num) (le_max_right _ _) (le_max_right _ _)
        _ ≤ _ := by
          apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
          have hm := abs_max_sub_max_le_abs (c := (0 : ℝ)) (1 - t) (1 - s)
          rw [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg] at hm
          exact hm
    exact hs.trans (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h hβ.le hβ'.le)
  · calc
      |integrand t - integrand s| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith [hnonneg t, hbounded s],
        by linarith [hbounded t, hnonneg s]⟩
      _ ≤ _ := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow (x := 1) zero_le_one (le_of_not_ge h) hβ.le

private theorem driver_flat {a t : ℝ} (ha : 0 < a) (ht : t ≤ 1) :
    driver a t = 1 := by
  simp [driver, max_eq_right (sub_nonpos.mpr ht), Real.zero_rpow ha.ne']

private theorem driver_right {a h : ℝ} (hh : 0 ≤ h) :
    driver a (1 + h) = 1 + h ^ a := by
  simp [driver, add_sub_cancel_left, max_eq_left hh]

private theorem integral_flat {a : ℝ} (ha : 0 < a) {x : ℝ → ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 2, x t = driver a t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (∫ s in (0 : ℝ)..t, x s) = t := by
  calc
    _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro s hs
      exact (hx s ⟨hs.1, by linarith [hs.2, ht.2]⟩).trans
        (driver_flat ha (hs.2.trans ht.2))
    _ = t := by simp

private theorem integrand_left {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) :
    integrand (1 - h) = h ^ (1 / 2 : ℝ) := by
  have hb : h ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hh hh' (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  unfold integrand
  rw [show 1 - (1 - h) = h by ring, max_eq_left hh, min_eq_right hb]

private theorem no_power_bound {r p K : ℝ} (hrp : r < p) (hK : 0 ≤ K)
    (hbound : ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → h ^ r ≤ K * h ^ p) : False := by
  let d : ℝ := p - r
  have hd : 0 < d := sub_pos.mpr hrp
  let z : ℝ := 1 / (K + 2)
  have hz : 0 < z := by dsimp [z]; positivity
  let h : ℝ := min (1 / 2) (z ^ d⁻¹)
  have hh : 0 < h := lt_min (by norm_num) (Real.rpow_pos_of_pos hz _)
  have he : (z ^ d⁻¹) ^ d = z := by
    rw [← Real.rpow_mul hz.le, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hhd : h ^ d ≤ z := he ▸ Real.rpow_le_rpow hh.le (min_le_right _ _) hd.le
  have hb := hbound h hh (min_le_left _ _)
  rw [show p = d + r by dsimp [d]; ring, Real.rpow_add hh] at hb
  have hhr := Real.rpow_pos_of_pos hh r
  have hle : 1 ≤ K * h ^ d := by
    apply le_of_mul_le_mul_right _ hhr
    simpa only [one_mul, mul_assoc] using hb
  have hzlt : K * z < 1 := by
    dsimp [z]
    rw [mul_one_div, div_lt_one (by linarith : 0 < K + 2)]
    linarith
  exact (not_lt_of_ge hle) ((mul_le_mul_of_nonneg_left hhd hK).trans_lt hzlt)

private theorem rough_of_holder {a : ℝ} {x : ℝ → ℝ} (hx : Continuous x)
    (hh : Holder a (Icc 0 3) x) :
    Rough a x (fun s t => (x t - x s)^2 / 2) := by
  refine ⟨hx.continuousOn, hh, ?_, ?_⟩
  · intro s u t
    ring
  · obtain ⟨C, hC, h⟩ := hh
    refine ⟨C^2 / 2, by positivity, ?_⟩
    intro s hs t ht
    have hh := h s hs t ht
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg (t - s))] at hsq
    rw [abs_of_nonneg (by positivity : 0 ≤ (x t - x s)^2 / 2)]
    rw [Nat.cast_ofNat, mul_comm a] at hsq
    linarith only [hsq]

theorem construction (a : ℝ) (ha : 1 / 3 < a) (ha' : a < 1 / 2) :
    ∃ b f : ℝ → ℝ, ∀ g : ℝ → ℝ, Continuous g → Holder a (Icc 0 3) g →
      (∀ t ∈ Icc (0 : ℝ) 2, g t = 0) →
      let x := fun t => b t + g t
      let A := fun s t => (x t - x s)^2 / 2
      let B := fun t => ∫ s in (0 : ℝ)..t, x s
      let Y := fun t => f (B t)
      Rough a x A ∧ (∀ β : ℝ, 0 < β → β < 1 / 2 → Holder β univ f) ∧
      ¬ Controlled a x Y ∧ ¬ Expansion x Y A := by
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  refine ⟨driver a, integrand, ?_⟩
  intro g hg hgh hg0 x A B Y
  have hx : ∀ t ∈ Icc (0 : ℝ) 2, x t = driver a t := by
    intro t ht
    change driver a t + g t = _
    rw [hg0 t ht, add_zero]
  have hcont : Continuous x := by
    have hc : Continuous (fun t : ℝ => max (t - 1) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact (continuous_const.add (hc.rpow_const (fun _ => Or.inr ha0.le))).add hg
  have hholder : Holder a (Icc 0 3) x := by
    obtain ⟨C, hC, h⟩ := hgh
    refine ⟨1 + C, by positivity, ?_⟩
    intro s hs t ht
    change |(driver a t + g t) - (driver a s + g s)| ≤ _
    rw [show driver a t + g t - (driver a s + g s) =
      (driver a t - driver a s) + (g t - g s) by ring, add_mul, one_mul]
    exact (abs_add_le ..).trans (add_le_add (driver_bound ha0.le ha1 s t) (h s hs t ht))
  have hxleft (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) : x (1 - h) = 1 := by
    exact (hx _ ⟨by linarith, by linarith⟩).trans (driver_flat ha0 (by linarith))
  have hxright (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) : x (1 + h) = 1 + h ^ a :=
    (hx _ ⟨by linarith, by linarith⟩).trans (driver_right hh)
  have hYleft (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) :
      Y (1 - h) = h ^ (1 / 2 : ℝ) := by
    change integrand (∫ s in (0 : ℝ)..(1 - h), x s) = _
    rw [integral_flat ha0 hx (t := 1 - h) ⟨by linarith, by linarith⟩]
    exact integrand_left hh (by linarith)
  have hx1 : x 1 = 1 := by simpa using hxleft 0 le_rfl (by norm_num)
  have hY1 : Y 1 = 0 := by simpa using hYleft 0 le_rfl (by norm_num)
  have hmem1 : (1 : ℝ) ∈ Icc 0 3 := ⟨by norm_num, by norm_num⟩
  refine ⟨rough_of_holder hcont hholder, fun _ => integrand_holder, ?_, ?_⟩
  · rintro ⟨D, _, C, hC, hrem⟩
    apply no_power_bound (r := 1 / 2) (p := 2 * a) (K := C) (by linarith) hC
    intro h hh hh'
    have hb := hrem (1 - h) ⟨by linarith, by linarith⟩ 1 hmem1 (by linarith)
    rw [hxleft h hh.le hh', hx1, hYleft h hh.le hh', hY1, sub_self, mul_zero,
      sub_zero, zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg hh.le _),
      show 1 - (1 - h) = h by ring] at hb
    exact hb
  · rintro ⟨D, I, _, p, C, hp, hC, hrem⟩
    let q : ℝ := (1 / 2 : ℝ) ^ a
    have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
    have hqdiff : 0 < q - q ^ 2 := by nlinarith [mul_pos hq (sub_pos.mpr hq')]
    apply no_power_bound (r := a + 1 / 2) (p := 1) (K := (12 * C) / (q - q ^ 2))
      (by linarith) (by positivity)
    intro h hh hh'
    have hs : (1 - h : ℝ) ∈ Icc 0 3 := ⟨by linarith, by linarith⟩
    have hlocal (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 3) (ht : t ∈ Icc (0 : ℝ) 3)
        (hst : s < t) (hl : t - s ≤ 2 * h) :
        |I t - I s - Y s * (x t - x s) - D s * ((x t - x s)^2 / 2)| ≤ 2 * C * h := by
      refine (hrem s hs t ht hst).trans ?_
      calc
        C * (t - s) ^ p ≤ C * (t - s) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst) (by linarith) hp.le) hC
        _ ≤ _ := by rw [Real.rpow_one]; nlinarith [mul_le_mul_of_nonneg_left hl hC]
    have hfirst := hlocal (1 - h) 1 hs hmem1 (by linarith) (by linarith)
    rw [hx1, hxleft h hh.le hh', sub_self, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, mul_zero, sub_zero, sub_zero] at hfirst
    have hcompare (k : ℝ) (hk : 0 < k) (hk' : k ≤ h) :
        |h ^ (1 / 2 : ℝ) * k ^ a + (D (1 - h) - D 1) * ((k ^ a)^2 / 2)|
          ≤ 6 * C * h := by
      have ht : (1 + k : ℝ) ∈ Icc 0 3 := ⟨by linarith, by linarith⟩
      have hst := hlocal (1 - h) (1 + k) hs ht (by linarith) (by linarith)
      have hut := hlocal 1 (1 + k) hmem1 ht (by linarith) (by linarith)
      rw [hxright k hk.le (hk'.trans hh'), hxleft h hh.le hh',
        hYleft h hh.le hh', add_sub_cancel_left] at hst
      rw [hxright k hk.le (hk'.trans hh'), hx1, hY1, add_sub_cancel_left,
        zero_mul, sub_zero] at hut
      obtain ⟨hfl, hfu⟩ := abs_le.mp hfirst
      obtain ⟨hsl, hsu⟩ := abs_le.mp hst
      obtain ⟨hul, huu⟩ := abs_le.mp hut
      exact abs_le.mpr ⟨by linarith only [hfl, hsu, hul], by linarith only [hfu, hsl, huu]⟩
    have hbig := hcompare h hh le_rfl
    have hsmall := hcompare (h / 2) (by linarith) (by linarith)
    have hhalf : (h / 2) ^ a = q * h ^ a := by
      rw [show h / 2 = (1 / 2) * h by ring, Real.mul_rpow (by norm_num) hh.le]
    rw [hhalf] at hsmall
    have hscale := mul_le_mul_of_nonneg_left (abs_le.mp hbig).1 (sq_nonneg q)
    have hsmall' := (abs_le.mp hsmall).2
    have hcoef : q ^ 2 ≤ 1 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq'.le)]
    have hbnd := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 6 * C * h by positivity)
    rw [Real.rpow_one]
    have hcancel : (q - q ^ 2) * (h ^ (1 / 2 : ℝ) * h ^ a) ≤ 12 * C * h := by
      calc
        _ = (h ^ (1 / 2 : ℝ) * (q * h ^ a) +
            (D (1 - h) - D 1) * ((q * h ^ a)^2 / 2)) -
            q ^ 2 * (h ^ (1 / 2 : ℝ) * h ^ a +
              (D (1 - h) - D 1) * ((h ^ a)^2 / 2)) := by ring
        _ ≤ _ := by linarith only [hscale, hsmall', hbnd]
    rw [Real.rpow_add hh]
    calc
      h ^ a * h ^ (1 / 2 : ℝ) ≤ (12 * C * h) / (q - q ^ 2) :=
        (le_div_iff₀ hqdiff).2 (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hcancel)
      _ = _ := by ring

end OMA.Aux_mo_284928

theorem OMA.solution : type_of% @OMA.S_mo_284928.main := by
  exact OMA.Aux_mo_284928.construction

