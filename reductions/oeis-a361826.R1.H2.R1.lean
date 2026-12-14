import OMAReductions.R_oeis_a361826_R1

/-!
# A sharp threshold at the first positive cosine lobe beyond n²

Writing x = 2πk − t turns the squared equation into D = t − n² sin²(t).
A root forces n²D ≤ 1, so k is the first centre past n² and the rational
n²/k is a continued-fraction convergent. The rational enclosure for π in
Mathlib rules out this window throughout the first 16384 inputs.
-/

-- Credit: @William7743
namespace OMA.R_oeis_a361826_R1_H2_R1

theorem lobe_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hcenter : (n : ℝ)^2 < 2 * Real.pi * (k : ℝ)) :
    (∃ x : ℝ, (0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x) ∧
      x ∈ Set.Icc (2 * Real.pi * (k : ℝ) - Real.pi / 2)
        (2 * Real.pi * (k : ℝ) + Real.pi / 2)) ↔
    ∃ t ∈ Set.Icc 0 (Real.pi / 2),
      2 * Real.pi * (k : ℝ) - (n : ℝ)^2 = t - (n : ℝ)^2 * (Real.sin t)^2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcos (t : ℝ) : Real.cos (2 * Real.pi * (k : ℝ) - t) = Real.cos t := by
    rw [show 2 * Real.pi * (k : ℝ) - t = -t + (k : ℝ) * (2 * Real.pi) by ring]
    rw [Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  constructor
  · rintro ⟨x, ⟨hx0, hx⟩, hxmem⟩
    have hsq : x = (n : ℝ)^2 * (Real.cos x)^2 := by
      calc
        x = (Real.sqrt x)^2 := (Real.sq_sqrt hx0).symm
        _ = ((n : ℝ) * Real.cos x)^2 := by rw [hx]
        _ = _ := by ring
    have hxbound : x ≤ (n : ℝ)^2 := by
      have hmul := mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg (Real.sin x))
      linarith [show (n : ℝ)^2 * (Real.sin x)^2 +
          (n : ℝ)^2 * (Real.cos x)^2 = (n : ℝ)^2 by
        rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]]
    let t := 2 * Real.pi * (k : ℝ) - x
    have hxt : x = 2 * Real.pi * (k : ℝ) - t := by dsimp [t]; ring
    have hcx : Real.cos x = Real.cos t := by rw [hxt, hcos]
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ Real.pi / 2 := by dsimp [t]; linarith [hxmem.1]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have hsum : (n : ℝ)^2 * (Real.sin t)^2 +
        (n : ℝ)^2 * (Real.cos t)^2 = (n : ℝ)^2 := by
      rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    rw [hcx] at hsq
    linarith
  · rintro ⟨t, ht, heq⟩
    let x := 2 * Real.pi * (k : ℝ) - t
    have hcenterBound : Real.pi / 2 ≤ 2 * Real.pi * (k : ℝ) := by
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hk1)]
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [ht.2]
    have hct : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hcx : Real.cos x = Real.cos t := hcos t
    have hsum : (n : ℝ)^2 * (Real.sin t)^2 +
        (n : ℝ)^2 * (Real.cos t)^2 = (n : ℝ)^2 := by
      rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    have hsq : x = ((n : ℝ) * Real.cos t)^2 := by
      rw [mul_pow]
      dsimp [x]
      linarith
    refine ⟨x, ⟨hx0, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hcx, hsq, Real.sqrt_sq (mul_nonneg hn0 hct)]
    · dsimp [x]; linarith [ht.2]
    · dsimp [x]; linarith [ht.1, Real.pi_pos]

theorem overshoot_le_one {N t D : ℝ} (hN : 0 ≤ N)
    (ht : 0 ≤ t) (ht' : t ≤ Real.pi / 2)
    (hD : D = t - N * (Real.sin t) ^ 2) : N * D ≤ 1 := by
  have hs := Real.mul_le_sin ht ht'
  have hc : 1 ≤ 4 / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  have ht2 : t ≤ 2 * Real.sin t := by
    have h := mul_le_mul_of_nonneg_right hc ht
    calc
      t ≤ (4 / Real.pi) * t := by simpa only [one_mul] using h
      _ = 2 * ((2 / Real.pi) * t) := by ring
      _ ≤ 2 * Real.sin t := by linarith
  have h := mul_le_mul_of_nonneg_left ht2 hN
  rw [hD]
  nlinarith [sq_nonneg (N * Real.sin t - 1)]

theorem exists_convergent {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hD : 0 < 2 * Real.pi * (k : ℝ) - (n : ℝ) ^ 2)
    (hprod : (n : ℝ) ^ 2 * (2 * Real.pi * (k : ℝ) - (n : ℝ) ^ 2) ≤ 1) :
    ∃ j, Real.convergent (2 * Real.pi) j = (n : ℚ) ^ 2 / k := by
  let D : ℝ := 2 * Real.pi * (k : ℝ) - (n : ℝ) ^ 2
  change 0 < D at hD
  change (n : ℝ) ^ 2 * D ≤ 1 at hprod
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hD1 : D ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn2 hD.le : D ≤ _)
      |>.trans hprod
  have hpi := mul_lt_mul_of_pos_right Real.pi_gt_three hkpos
  have hn2k : 2 * (k : ℝ) < (n : ℝ) ^ 2 := by
    dsimp [D] at hD1
    linarith
  have hsmall : (2 * (k : ℝ)) * D < 1 :=
    (mul_lt_mul_of_pos_right hn2k hD).trans_le hprod
  let q : ℚ := (n : ℚ) ^ 2 / k
  have hq : q = Rat.divInt ((n : ℤ) ^ 2) (k : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  have hd : q.den ∣ k := by
    exact_mod_cast (hq ▸ Rat.den_dvd ((n : ℤ) ^ 2) (k : ℤ))
  have hden : (q.den : ℝ) ≤ k := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < k) hd
  have hdenpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hqR : (q : ℝ) = (n : ℝ) ^ 2 / k := by
    dsimp [q]
    push_cast
    rfl
  have hdiff : 2 * Real.pi - (q : ℝ) = D / k := by
    dsimp only [D]
    rw [hqR, sub_div]
    rw [mul_div_cancel_right₀ (2 * Real.pi) hkpos.ne']
  have herr : |2 * Real.pi - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hdiff, abs_of_pos (div_pos hD hkpos)]
    calc
      D / k < 1 / (2 * (k : ℝ) ^ 2) := by
        apply (div_lt_div_iff₀ hkpos (by positivity)).2
        calc
          D * (2 * (k : ℝ) ^ 2) = ((2 * (k : ℝ)) * D) * k := by ring
          _ < 1 * (k : ℝ) := mul_lt_mul_of_pos_right hsmall hkpos
      _ ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
  obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent herr
  exact ⟨j, hj.symm⟩

theorem first_centre {n k : ℕ} (hn : 1 ≤ n)
    (hlo : (n:ℝ)^2 < 2*Real.pi*(k:ℝ))
    (hsmall : (n:ℝ)^2 * (2*Real.pi*(k:ℝ)-(n:ℝ)^2) ≤ 1) :
    k = ⌊(n:ℝ)^2/(2*Real.pi)⌋₊ + 1 := by
  have hpi := Real.pi_gt_three
  have hp : 0 < 2*Real.pi := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hgap : 2*Real.pi*(k:ℝ)-(n:ℝ)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hlo.le)]
  let z := ⌊(n:ℝ)^2/(2*Real.pi)⌋₊
  have hz0 : (z:ℝ) ≤ (n:ℝ)^2/(2*Real.pi) := Nat.floor_le (by positivity)
  have hz1 : (n:ℝ)^2/(2*Real.pi) < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hkl : (z:ℝ)<k := hz0.trans_lt ((div_lt_iff₀ hp).2 (by linarith))
  have hklo : z<k := by exact_mod_cast hkl
  change k=z+1
  by_contra hne
  have hkhi : z+2≤k := by omega
  have hkhi' : (z:ℝ)+2≤k := by exact_mod_cast hkhi
  have hmul := mul_le_mul_of_nonneg_left hkhi' hp.le
  have hz := (div_lt_iff₀ hp).1 hz1
  nlinarith

private def lowerK (n : ℕ) : ℕ :=
  100000000000000000000 * n ^ 2 / 628318530717958647694 + 1

private def good (n : ℕ) : Bool :=
  decide (100000000000000000000 * (n ^ 4 + 1) <
    628318530717958647692 * lowerK n * n ^ 2)

private def check : ℕ → ℕ → Bool
  | 0, first => good first
  | fuel + 1, first => check fuel first && check fuel (first + 2 ^ fuel)

private theorem check_sound (fuel first n : ℕ) (h : check fuel first = true)
    (hf : first ≤ n) (hn : n < first + 2 ^ fuel) : good n = true := by
  induction fuel generalizing first with
  | zero =>
    have he : first = n := by simp at hn; omega
    simpa [check, he] using h
  | succ fuel ih =>
    rw [check, Bool.and_eq_true] at h
    rw [pow_succ] at hn
    by_cases hh : n < first + 2 ^ fuel
    · exact ih first h.1 hf hh
    · exact ih (first + 2 ^ fuel) h.2 (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem checked : check 14 1 = true := by decide +kernel

theorem no_close_small {n k : ℕ} (hn : 1 ≤ n) (hb : n ≤ 16384)
    (hd : (n : ℝ)^2 < 2 * Real.pi * (k : ℝ)) :
    1 < (n : ℝ)^2 * (2 * Real.pi * (k : ℝ) - (n : ℝ)^2) := by
  have hpL : (628318530717958647692 : ℝ) < 100000000000000000000 * (2 * Real.pi) := by
    linarith [Real.pi_gt_d20]
  have hpU : 100000000000000000000 * (2 * Real.pi) < (628318530717958647694 : ℝ) := by
    linarith [Real.pi_lt_d20]
  have hku : 100000000000000000000 * n ^ 2 < 628318530717958647694 * k := by
    exact_mod_cast (calc
      (100000000000000000000 : ℝ) * (n : ℝ)^2 <
          100000000000000000000 * (2 * Real.pi * (k : ℝ)) :=
        mul_lt_mul_of_pos_left hd (by norm_num)
      _ = (100000000000000000000 * (2 * Real.pi)) * (k : ℝ) := by ring
      _ ≤ 628318530717958647694 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hpU.le (Nat.cast_nonneg k))
  have hk : lowerK n ≤ k := by
    have hdiv := (Nat.div_lt_iff_lt_mul (by decide : 0 < 628318530717958647694)).2
      (show 100000000000000000000 * n ^ 2 < k * 628318530717958647694 by
        simpa [Nat.mul_comm] using hku)
    exact hdiv
  have hc := check_sound 14 1 n checked hn (by norm_num; omega)
  unfold good at hc
  have hc' := of_decide_eq_true hc
  have hh : 100000000000000000000 * (n ^ 4 + 1) < 628318530717958647692 * k * n ^ 2 :=
    lt_of_lt_of_le hc' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
  have hhR : (100000000000000000000 : ℝ) * ((n : ℝ)^4 + 1) <
      628318530717958647692 * (k : ℝ) * (n : ℝ)^2 := by exact_mod_cast hh
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpL.le (Nat.cast_nonneg k)) (sq_nonneg (n : ℝ))
  nlinarith only [hhR, hmul]

theorem empty_small {n k : ℕ} (hn : 1 ≤ n) (hb : n ≤ 16384)
    (hc : (n:ℝ)^2 < 2*Real.pi*(k:ℝ)) :
    {x : ℝ | 0 ≤ x ∧ (n:ℝ)*Real.cos x=Real.sqrt x} ∩
      Set.Icc (2*Real.pi*(k:ℝ)-Real.pi/2) (2*Real.pi*(k:ℝ)+Real.pi/2) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hk : 1 ≤ k := by
    by_contra! hk
    have : k=0 := by omega
    simp [this, not_lt_of_ge (sq_nonneg (n:ℝ))] at hc
  obtain ⟨t,ht,he⟩ := (lobe_iff n k hn hk hc).1 ⟨x,hx⟩
  exact (not_lt_of_ge (overshoot_le_one (sq_nonneg _) ht.1 ht.2 he)) (no_close_small hn hb hc)

/-- Exact range of positive overshoots reached by a lobe with parameter q. -/
def H1 : Prop :=
  ∀ q D : ℝ, 4 ≤ q → 0 < D →
    ((∃ t ∈ Set.Icc 0 (Real.pi/2), D=t-q*(Real.sin t)^2) ↔
      D ≤ Real.arcsin (1/q)/2-q*(Real.sin (Real.arcsin (1/q)/2))^2)

/-- Above the certified range, only lower continued-fraction convergents at
the first period centre past n² can cause an extra root. -/
def H2 : Prop :=
  ∀ n : ℕ, 16384 < n →
    let q := (n:ℝ)^2
    let k := ⌊q/(2*Real.pi)⌋₊ + 1
    (∃ j, Real.convergent (2*Real.pi) j = (n:ℚ)^2 / k) →
    Real.arcsin (1/q)/2-q*(Real.sin (Real.arcsin (1/q)/2))^2 < 2*Real.pi*(k:ℝ)-q

theorem main : H1 → H2 → OMA.R_oeis_a361826_R1.H2 := by
  intro hpeak hbound n k hn hc
  by_cases hb : n ≤ 16384
  · exact empty_small hn hb hc
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hk : 1 ≤ k := by
    by_contra! hk
    have : k=0 := by omega
    simp [this, not_lt_of_ge (sq_nonneg (n:ℝ))] at hc
  obtain ⟨t,ht,he⟩ := (lobe_iff n k hn hk hc).1 ⟨x,hx⟩
  have hprod := overshoot_le_one (sq_nonneg _) ht.1 ht.2 he
  have hconv := exists_convergent hn hk (sub_pos.mpr hc) hprod
  have hfirst := first_centre hn hc hprod
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  have hmax := (hpeak ((n:ℝ)^2) _ (by nlinarith) (sub_pos.mpr hc)).1 ⟨t,ht,he⟩
  have hb' := hbound n (by omega)
  dsimp only at hb'
  rw [← hfirst] at hb'
  exact (not_lt_of_ge hmax) (hb' hconv)


end OMA.R_oeis_a361826_R1_H2_R1
