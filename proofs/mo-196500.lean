import OMAStatements.S_mo_196500

open OMA.S_mo_196500 MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal Classical

namespace OMA.P_mo_196500

abbrev Idx := Option (Σ m : ℕ, Fin (2 ^ m))
abbrev Ω := Idx → ℝ

noncomputable def P : Measure Ω :=
  Measure.infinitePi (fun _ : Idx => gaussianReal 0 1)

instance : IsProbabilityMeasure P := by
  unfold P; infer_instance

lemma P_map_eval (idx : Idx) : P.map (fun ω : Ω => ω idx) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ idx

def fdyad (m j : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((2 : ℝ) ^ m * t - (j : ℝ)))

noncomputable def tent (m j : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt 2) ^ m / 2 ^ (m + 1) * (fdyad (m + 1) (2 * j) t - fdyad (m + 1) (2 * j + 1) t)

noncomputable def phi : Idx → ℝ → ℝ
  | none, t => t
  | some ⟨m, j⟩, t => tent m j.1 t

noncomputable def Cdyad (M : ℕ) (t u : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ M) * ∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u

def idxEmbed (m : ℕ) : Fin (2 ^ m) ↪ Idx :=
  ⟨fun j => some ⟨m, j⟩, fun _ _ h => by simpa using h⟩

def idxFinset (M : ℕ) : Finset Idx :=
  insert none ((Finset.range M).biUnion fun m =>
    (Finset.univ : Finset (Fin (2 ^ m))).map (idxEmbed m))

lemma fdyad_nonneg (m j : ℕ) (t : ℝ) : 0 ≤ fdyad m j t := le_max_left _ _

lemma fdyad_le_one (m j : ℕ) (t : ℝ) : fdyad m j t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma fdyad_zero_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : fdyad 0 0 t = t := by
  simp [fdyad, min_eq_right ht1, max_eq_right ht0]

lemma fdyad_at_zero (m j : ℕ) : fdyad m j 0 = 0 := by
  simp only [fdyad, mul_zero, zero_sub]
  have hj : -(j : ℝ) ≤ 0 := by positivity |> fun h => neg_nonpos.mpr h
  exact max_eq_left ((min_le_right _ _).trans hj)

lemma fdyad_eq_zero_of_le {m j : ℕ} {t : ℝ} (h : (2 : ℝ) ^ m * t ≤ (j : ℝ)) :
    fdyad m j t = 0 := by
  simp only [fdyad]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma fdyad_eq_one_of_le {m j : ℕ} {t : ℝ} (h : (j : ℝ) + 1 ≤ (2 : ℝ) ^ m * t) :
    fdyad m j t = 1 := by
  simp only [fdyad]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma fdyad_eq_linear {m j : ℕ} {t : ℝ} (h1 : (j : ℝ) ≤ (2 : ℝ) ^ m * t)
    (h2 : (2 : ℝ) ^ m * t ≤ (j : ℝ) + 1) :
    fdyad m j t = (2 : ℝ) ^ m * t - (j : ℝ) := by
  simp only [fdyad]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma fdyad_add (m j : ℕ) (t : ℝ) :
    fdyad (m + 1) (2 * j) t + fdyad (m + 1) (2 * j + 1) t = 2 * fdyad m j t := by
  set x : ℝ := (2 : ℝ) ^ m * t - (j : ℝ)
  have h1 : (2 : ℝ) ^ (m + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * x := by
    push_cast; rw [pow_succ]; ring
  have h2 : (2 : ℝ) ^ (m + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * x - 1 := by
    push_cast; rw [pow_succ]; ring
  simp only [fdyad, h1, h2]
  change max 0 (min 1 (2 * x)) + max 0 (min 1 (2 * x - 1)) = 2 * max 0 (min 1 x)
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [min_eq_right (by linarith : x ≤ 1), max_eq_left hx0,
        min_eq_right (by linarith : 2 * x ≤ 1), max_eq_left (by linarith),
        min_eq_right (by linarith : 2 * x - 1 ≤ 1), max_eq_left (by linarith)]
    ring
  · rcases le_or_gt x (1 / 2) with hx1 | hx1
    · rw [min_eq_right (by linarith : x ≤ 1), max_eq_right (le_of_lt hx0),
          min_eq_right (by linarith : 2 * x ≤ 1), max_eq_right (by linarith),
          min_eq_right (by linarith : 2 * x - 1 ≤ 1), max_eq_left (by linarith)]
      ring
    · rcases le_or_gt x 1 with hx2 | hx2
      · rw [min_eq_right hx2, max_eq_right (le_of_lt hx0),
            min_eq_left (by linarith : 1 ≤ 2 * x), max_eq_right zero_le_one,
            min_eq_right (by linarith : 2 * x - 1 ≤ 1), max_eq_right (by linarith)]
        ring
      · rw [min_eq_left (le_of_lt hx2), max_eq_right zero_le_one,
            min_eq_left (by linarith : 1 ≤ 2 * x), max_eq_right zero_le_one,
            min_eq_left (by linarith : 1 ≤ 2 * x - 1), max_eq_right zero_le_one]
        ring

lemma tent_at_zero (m j : ℕ) : tent m j 0 = 0 := by
  simp [tent, fdyad_at_zero]

lemma tent_continuous (m j : ℕ) : Continuous (tent m j) := by
  unfold tent fdyad
  fun_prop

lemma tent_abs_le (m j : ℕ) (t : ℝ) :
    |tent m j t| ≤ (Real.sqrt 2) ^ m / 2 ^ (m + 1) := by
  unfold tent
  have hc : 0 ≤ (Real.sqrt 2) ^ m / (2 : ℝ) ^ (m + 1) := by positivity
  rw [abs_mul, abs_of_nonneg hc]
  have h0 : 0 ≤ fdyad (m + 1) (2 * j) t := fdyad_nonneg _ _ _
  have h1 : fdyad (m + 1) (2 * j) t ≤ 1 := fdyad_le_one _ _ _
  have h2 : 0 ≤ fdyad (m + 1) (2 * j + 1) t := fdyad_nonneg _ _ _
  have h3 : fdyad (m + 1) (2 * j + 1) t ≤ 1 := fdyad_le_one _ _ _
  have hd : |fdyad (m + 1) (2 * j) t - fdyad (m + 1) (2 * j + 1) t| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc (Real.sqrt 2) ^ m / 2 ^ (m + 1) * |fdyad (m + 1) (2 * j) t - fdyad (m + 1) (2 * j + 1) t|
      ≤ (Real.sqrt 2) ^ m / 2 ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left hd hc
    _ = (Real.sqrt 2) ^ m / 2 ^ (m + 1) := mul_one _

lemma tent_eq_zero_of_le {m j : ℕ} {t : ℝ} (h : (2 : ℝ) ^ m * t ≤ (j : ℝ)) :
    tent m j t = 0 := by
  unfold tent
  have h1 : (2 : ℝ) ^ (m + 1) * t ≤ ((2 * j : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; linarith
  have h2 : (2 : ℝ) ^ (m + 1) * t ≤ ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; linarith
  rw [fdyad_eq_zero_of_le h1, fdyad_eq_zero_of_le h2, sub_self, mul_zero]

lemma tent_eq_zero_of_ge {m j : ℕ} {t : ℝ} (h : (j : ℝ) + 1 ≤ (2 : ℝ) ^ m * t) :
    tent m j t = 0 := by
  unfold tent
  have h1 : ((2 * j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) * t := by
    push_cast; rw [pow_succ]; linarith
  have h2 : ((2 * j + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) * t := by
    push_cast; rw [pow_succ]; linarith
  rw [fdyad_eq_one_of_le h1, fdyad_eq_one_of_le h2, sub_self, mul_zero]

lemma tent_unique_support {m j₁ j₂ : ℕ} {t : ℝ} (h₁ : tent m j₁ t ≠ 0) (h₂ : tent m j₂ t ≠ 0) :
    j₁ = j₂ := by
  have ha : (j₁ : ℝ) < (2 : ℝ) ^ m * t := by
    by_contra h; exact h₁ (tent_eq_zero_of_le (not_lt.mp h))
  have hb : (2 : ℝ) ^ m * t < (j₁ : ℝ) + 1 := by
    by_contra h; exact h₁ (tent_eq_zero_of_ge (not_lt.mp h))
  have hc : (j₂ : ℝ) < (2 : ℝ) ^ m * t := by
    by_contra h; exact h₂ (tent_eq_zero_of_le (not_lt.mp h))
  have hd : (2 : ℝ) ^ m * t < (j₂ : ℝ) + 1 := by
    by_contra h; exact h₂ (tent_eq_zero_of_ge (not_lt.mp h))
  have hlt1 : j₁ < j₂ + 1 := by exact_mod_cast (ha.trans hd)
  have hlt2 : j₂ < j₁ + 1 := by exact_mod_cast (hc.trans hb)
  omega

lemma tent_eq_zero_at_nat {m j k : ℕ} {t : ℝ} (ht : (2 : ℝ) ^ m * t = (k : ℝ)) :
    tent m j t = 0 := by
  rcases le_or_gt k j with hkj | hkj
  · exact tent_eq_zero_of_le (by rw [ht]; exact_mod_cast hkj)
  · exact tent_eq_zero_of_ge (by rw [ht]; exact_mod_cast hkj)

lemma tent_at_mid (m r : ℕ) :
    tent m r (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) =
      (Real.sqrt 2) ^ m / 2 ^ (m + 1) := by
  unfold tent
  have h2m : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ (m + 1) * (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) =
      ((2 * r + 1 : ℕ) : ℝ) := by field_simp
  have h1 : fdyad (m + 1) (2 * r) (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) = 1 :=
    fdyad_eq_one_of_le (by rw [hmul]; push_cast; linarith)
  have h2 : fdyad (m + 1) (2 * r + 1) (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) = 0 :=
    fdyad_eq_zero_of_le (by rw [hmul])
  rw [h1, h2, sub_zero, mul_one]

lemma tent_at_mid_ne {m r j : ℕ} (h : j ≠ r) :
    tent m j (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) = 0 := by
  have hmul : (2 : ℝ) ^ m * (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) = (r : ℝ) + 1 / 2 := by
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ]; push_cast; field_simp
  rcases lt_or_gt_of_ne h with hlt | hgt
  · apply tent_eq_zero_of_ge
    rw [hmul]
    have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
    linarith
  · apply tent_eq_zero_of_le
    rw [hmul]
    have : (r : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
    linarith

lemma fdyad_mid_affine {n m k r : ℕ} (hnm : n + 1 ≤ m) :
    fdyad (n + 1) k (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) =
      (fdyad (n + 1) k ((r : ℝ) / (2 : ℝ) ^ m) +
       fdyad (n + 1) k (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2 := by
  set d : ℕ := 2 ^ (m - (n + 1))
  have hd_pos : 0 < d := by positivity
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (n + 1) * (d : ℝ) := by
    dsimp only [d]; push_cast; rw [← pow_add, Nat.add_sub_of_le hnm]
  have hpow1 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (n + 1) * (2 * (d : ℝ)) := by
    rw [pow_succ, hpow]; ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  have h2n_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hl : (2 : ℝ) ^ (n + 1) * ((r : ℝ) / (2 : ℝ) ^ m) = (r : ℝ) / (d : ℝ) := by
    rw [hpow]; field_simp
  have hr : (2 : ℝ) ^ (n + 1) * (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) = ((r : ℝ) + 1) / (d : ℝ) := by
    rw [hpow]; push_cast; field_simp
  have hm : (2 : ℝ) ^ (n + 1) * (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) =
      (2 * (r : ℝ) + 1) / (2 * (d : ℝ)) := by
    rw [hpow1]; push_cast; field_simp
  set q : ℕ := r / d
  have hq1 : (q : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
    exact_mod_cast Nat.div_mul_le_self r d
  have hq2 : ((r : ℝ) + 1) / (d : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
    have hlt : r < (q + 1) * d := by
      have := Nat.lt_div_mul_add (a := r) hd_pos
      simpa [q, add_mul, one_mul] using this
    have hle : r + 1 ≤ (q + 1) * d := hlt
    exact_mod_cast hle
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hlr : (r : ℝ) / (d : ℝ) ≤ ((r : ℝ) + 1) / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hd_rpos.le
  have hqm1 : (q : ℝ) ≤ (2 * (r : ℝ) + 1) / (2 * (d : ℝ)) := by
    have : (r : ℝ) / (d : ℝ) ≤ (2 * (r : ℝ) + 1) / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ hd_rpos (by positivity)]
      linarith
    linarith
  have hqm2 : (2 * (r : ℝ) + 1) / (2 * (d : ℝ)) ≤ (q : ℝ) + 1 := by
    have : (2 * (r : ℝ) + 1) / (2 * (d : ℝ)) ≤ ((r : ℝ) + 1) / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_rpos]
      linarith
    linarith
  rcases lt_trichotomy k q with hkq | rfl | hkq
  · have hk1 : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hkq
    rw [fdyad_eq_one_of_le (by linarith), fdyad_eq_one_of_le (by linarith),
        fdyad_eq_one_of_le (by linarith)]
    ring
  · rw [fdyad_eq_linear (by linarith) (by linarith),
        fdyad_eq_linear (by linarith) (by linarith),
        fdyad_eq_linear (by linarith) (by linarith), hl, hr, hm]
    field_simp; ring
  · have hk1 : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkq
    rw [fdyad_eq_zero_of_le (by linarith), fdyad_eq_zero_of_le (by linarith),
        fdyad_eq_zero_of_le (by linarith)]
    ring

lemma tent_mid_zero_of_lt {n m j r : ℕ} (hnm : n < m) :
    tent n j (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) -
      (tent n j ((r : ℝ) / (2 : ℝ) ^ m) + tent n j (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2 = 0 := by
  unfold tent
  rw [fdyad_mid_affine (k := 2 * j) hnm, fdyad_mid_affine (k := 2 * j + 1) hnm]
  ring

lemma tent_mid_zero_of_gt {n m j r : ℕ} (hmn : m < n) :
    tent n j (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) -
      (tent n j ((r : ℝ) / (2 : ℝ) ^ m) + tent n j (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2 = 0 := by
  have h1 : tent n j (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) = 0 := by
    apply tent_eq_zero_at_nat (k := 2 ^ (n - (m + 1)) * (2 * r + 1))
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - (m + 1)) * (2 : ℝ) ^ (m + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [hpow]; push_cast; field_simp
  have h2 : tent n j ((r : ℝ) / (2 : ℝ) ^ m) = 0 := by
    apply tent_eq_zero_at_nat (k := 2 ^ (n - m) * r)
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [hpow]; push_cast; field_simp
  have h3 : tent n j (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) = 0 := by
    apply tent_eq_zero_at_nat (k := 2 ^ (n - m) * (r + 1))
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [hpow]; push_cast; field_simp
  rw [h1, h2, h3]; ring

lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (N : ℕ) (g : ℕ → α) :
    ∑ k ∈ Finset.range (2 * N), g k = ∑ j ∈ Finset.range N, (g (2 * j) + g (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

lemma Cdyad_succ (M : ℕ) (t u : ℝ) :
    Cdyad (M + 1) t u = Cdyad M t u + ∑ j : Fin (2 ^ M), tent M j.1 t * tent M j.1 u := by
  unfold Cdyad
  rw [show 2 ^ (M + 1) = 2 * 2 ^ M by ring, sum_range_two_mul,
      Fin.sum_univ_eq_sum_range (fun j => tent M j t * tent M j u)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold tent
  have hsq : ((Real.sqrt 2) ^ M) ^ 2 = (2 : ℝ) ^ M := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hadd_t := fdyad_add M j t
  have hadd_u := fdyad_add M j u
  have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
  have h2M1 : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by rw [pow_succ]; ring
  set a := fdyad (M + 1) (2 * j) t
  set b := fdyad (M + 1) (2 * j + 1) t
  set c := fdyad (M + 1) (2 * j) u
  set d := fdyad (M + 1) (2 * j + 1) u
  have hft : fdyad M j t = (a + b) / 2 := by linarith
  have hfu : fdyad M j u = (c + d) / 2 := by linarith
  rw [hft, hfu, h2M1]
  have hprod : ((Real.sqrt 2) ^ M / (2 * (2 : ℝ) ^ M) * (a - b)) *
      ((Real.sqrt 2) ^ M / (2 * (2 : ℝ) ^ M) * (c - d)) =
      (((Real.sqrt 2) ^ M) ^ 2 / (4 * (2 : ℝ) ^ M * (2 : ℝ) ^ M)) * ((a - b) * (c - d)) := by ring
  rw [hprod, hsq]
  field_simp
  ring

lemma sum_idxFinset_phi (M : ℕ) {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ idx ∈ idxFinset M, phi idx t * phi idx u = Cdyad M t u := by
  induction M with
  | zero =>
    simp [idxFinset, phi, Cdyad, fdyad_zero_eq ht0 ht1, fdyad_zero_eq hu0 hu1]
  | succ M ih =>
    have hsplit : idxFinset (M + 1) = idxFinset M ∪
        (Finset.univ : Finset (Fin (2 ^ M))).map (idxEmbed M) := by
      ext x
      simp only [idxFinset, idxEmbed, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (rfl | ⟨m, hm | rfl, j, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨m, hm, j, rfl⟩)
        · exact Or.inr ⟨j, rfl⟩
      · rintro ((rfl | ⟨m, hm, j, rfl⟩) | ⟨j, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨m, Or.inl hm, j, rfl⟩
        · exact Or.inr ⟨M, Or.inr rfl, j, rfl⟩
    have hdisj : Disjoint (idxFinset M)
        ((Finset.univ : Finset (Fin (2 ^ M))).map (idxEmbed M)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [idxEmbed, Finset.mem_map, Finset.mem_univ, true_and] at hx2
      rcases hx2 with ⟨j, rfl⟩
      simp only [idxFinset, idxEmbed, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_map, Finset.mem_univ, true_and, reduceCtorEq, false_or] at hx1
      rcases hx1 with ⟨m, hm, j', hj'⟩
      have hmeq : m = M := congrArg Sigma.fst (Option.some.inj hj')
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_map, Cdyad_succ]
    rfl

lemma Cdyad_symm (M : ℕ) (t u : ℝ) : Cdyad M t u = Cdyad M u t := by
  unfold Cdyad
  congr 1
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma Cdyad_approx_le (M : ℕ) {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htu : t ≤ u) :
    |Cdyad M t u - t| ≤ 1 / (2 : ℝ) ^ M := by
  set K : ℕ := Nat.floor ((2 : ℝ) ^ M * t)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ M * t := Nat.floor_le (by positivity)
  have hK_lt : (2 : ℝ) ^ M * t < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_bound : K ≤ 2 ^ M := by
    have : (K : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
      calc (K : ℝ) ≤ (2 : ℝ) ^ M * t := hK_le
        _ ≤ (2 : ℝ) ^ M * 1 := by nlinarith
        _ = ((2 ^ M : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast this
  have hsum_lower : (K : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u := by
    have hsub : Finset.range K ⊆ Finset.range (2 ^ M) := Finset.range_mono hK_bound
    calc (K : ℝ) = ∑ _j ∈ Finset.range K, (1 : ℝ) := by simp
      _ = ∑ j ∈ Finset.range K, fdyad M j t * fdyad M j u := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjK : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
        rw [fdyad_eq_one_of_le (by linarith), fdyad_eq_one_of_le (by nlinarith)]
        ring
      _ ≤ ∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          mul_nonneg (fdyad_nonneg _ _ _) (fdyad_nonneg _ _ _)
  have hsum_upper : ∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u ≤ (K : ℝ) + 1 := by
    have hzero : ∀ j ∈ Finset.range (2 ^ M), K + 1 ≤ j → fdyad M j t * fdyad M j u = 0 := by
      intro j _ hj
      have hj' : (K : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [fdyad_eq_zero_of_le (by linarith), zero_mul]
    have hle1 : ∀ j, fdyad M j t * fdyad M j u ≤ 1 := fun j =>
      mul_le_one₀ (fdyad_le_one _ _ _) (fdyad_nonneg _ _ _) (fdyad_le_one _ _ _)
    calc ∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u
        = ∑ j ∈ Finset.range (min (2 ^ M) (K + 1)), fdyad M j t * fdyad M j u := by
          refine (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun j hj hnot => ?_).symm
          rw [Finset.mem_range] at hj hnot
          exact hzero j (Finset.mem_range.mpr hj) (by omega)
      _ ≤ ∑ _j ∈ Finset.range (min (2 ^ M) (K + 1)), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hle1 j
      _ = ((min (2 ^ M) (K + 1) : ℕ) : ℝ) := by simp
      _ ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
      _ = (K : ℝ) + 1 := by push_cast; ring
  have hC : Cdyad M t u - t =
      (1 / (2 : ℝ) ^ M) * ((∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u) - (2 : ℝ) ^ M * t) := by
    unfold Cdyad; field_simp
  rw [hC, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ M)]
  calc 1 / (2 : ℝ) ^ M * |∑ j ∈ Finset.range (2 ^ M), fdyad M j t * fdyad M j u - (2 : ℝ) ^ M * t|
      ≤ 1 / (2 : ℝ) ^ M * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 1 / (2 : ℝ) ^ M := mul_one _

lemma tendsto_Cdyad {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (fun M => Cdyad M t u) atTop (𝓝 (min t u)) := by
  have hbound : ∀ M, |Cdyad M t u - min t u| ≤ (1 / 2 : ℝ) ^ M := by
    intro M
    have hpow : (1 / (2 : ℝ) ^ M) = (1 / 2 : ℝ) ^ M := by rw [one_div_pow]
    rw [← hpow]
    rcases le_total t u with htu | hut
    · rw [min_eq_left htu]; exact Cdyad_approx_le M ht0 ht1 htu
    · rw [min_eq_right hut, Cdyad_symm]; exact Cdyad_approx_le M hu0 hu1 hut
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h0 : Tendsto (fun M : ℕ => (1 / 2 : ℝ) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨N, fun M hM => ?_⟩
  rw [Real.dist_eq]
  have hM' := hN M hM
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM'
  exact (hbound M).trans_lt hM'

lemma integrable_pow_four_gaussian :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h4 := (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : ℝ≥0)).norm_rpow
    (by norm_num : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
  rw [memLp_one_iff_integrable] at h4
  refine h4.congr (ae_of_all _ fun x => ?_)
  dsimp only [id]
  rw [Real.norm_eq_abs, show ((4 : ℝ≥0) : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
  rw [this, sq_abs]; ring

lemma integrable_sq_gaussian :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)).integrable_sq

lemma integral_sq_gaussian : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at h
  simpa [ProbabilityTheory.integral_id_gaussianReal] using h

def badSet (m : ℕ) : Set Ω :=
  {ω | ∃ j : Fin (2 ^ m), (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|}

def goodSet : Set Ω :=
  ⋃ M : ℕ, ⋂ m ≥ M, (badSet m)ᶜ

lemma measurableSet_badSet (m : ℕ) : MeasurableSet (badSet m) := by
  have : badSet m = ⋃ j : Fin (2 ^ m), {ω : Ω | (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|} := by
    ext ω; simp [badSet]
  rw [this]
  refine MeasurableSet.iUnion fun j => measurableSet_le measurable_const ?_
  exact continuous_abs.measurable.comp (measurable_pi_apply _)

lemma measurableSet_goodSet : MeasurableSet goodSet :=
  MeasurableSet.iUnion fun _ => MeasurableSet.biInter (Set.to_countable _) fun _ _ =>
    (measurableSet_badSet _).compl

lemma P_badSet_le (m : ℕ) :
    P (badSet m) ≤ ENNReal.ofReal ((∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) * (81 / 128 : ℝ) ^ m) := by
  set C4 : ℝ := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1
  have hC4 : 0 ≤ C4 := integral_nonneg fun x => by positivity
  have hsingle : ∀ j : Fin (2 ^ m),
      P {ω : Ω | (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|} ≤
        ENNReal.ofReal (C4 / ((4 / 3 : ℝ) ^ m) ^ 4) := by
    intro j
    have hmap : P.map (fun ω : Ω => ω (some ⟨m, j⟩)) = gaussianReal 0 1 :=
      P_map_eval _
    have hset : {ω : Ω | (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|} =
        (fun ω : Ω => ω (some ⟨m, j⟩)) ⁻¹' {x : ℝ | (4 / 3 : ℝ) ^ m ≤ |x|} := rfl
    have hm_set : MeasurableSet {x : ℝ | (4 / 3 : ℝ) ^ m ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    rw [hset, ← Measure.map_apply (measurable_pi_apply (some ⟨m, j⟩ : Idx)) hm_set, hmap]
    set r : ℝ := (4 / 3 : ℝ) ^ m
    have hr : 0 < r := by positivity
    have hsub : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ^ 4 ≤ x ^ 4} := by
      intro x hx
      change r ≤ |x| at hx
      change r ^ 4 ≤ x ^ 4
      have h1 : r ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hr.le hx 4
      have h2 : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [sq_abs]
          _ = x ^ 4 := by ring
      linarith
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x : ℝ => (by positivity : 0 ≤ x ^ 4)) integrable_pow_four_gaussian (r ^ 4)
    have hreal : (gaussianReal 0 1).real {x : ℝ | r ^ 4 ≤ x ^ 4} ≤ C4 / r ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc gaussianReal 0 1 {x : ℝ | r ≤ |x|}
        ≤ gaussianReal 0 1 {x : ℝ | r ^ 4 ≤ x ^ 4} := measure_mono hsub
      _ = ENNReal.ofReal ((gaussianReal 0 1).real {x : ℝ | r ^ 4 ≤ x ^ 4}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C4 / r ^ 4) := ENNReal.ofReal_le_ofReal hreal
  have hunion : badSet m = ⋃ j : Fin (2 ^ m), {ω : Ω | (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|} := by
    ext ω; simp [badSet]
  rw [hunion]
  calc P (⋃ j : Fin (2 ^ m), {ω : Ω | (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|})
      ≤ ∑ j : Fin (2 ^ m), P {ω : Ω | (4 / 3 : ℝ) ^ m ≤ |ω (some ⟨m, j⟩)|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin (2 ^ m), ENNReal.ofReal (C4 / ((4 / 3 : ℝ) ^ m) ^ 4) :=
        Finset.sum_le_sum fun j _ => hsingle j
    _ = (2 ^ m : ℕ) * ENNReal.ofReal (C4 / ((4 / 3 : ℝ) ^ m) ^ 4) := by simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ m) * ENNReal.ofReal (C4 / ((4 / 3 : ℝ) ^ m) ^ 4) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ m * (C4 / ((4 / 3 : ℝ) ^ m) ^ 4)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (C4 * (81 / 128 : ℝ) ^ m) := by
        congr 1
        have : ((4 / 3 : ℝ) ^ m) ^ 4 = ((256 / 81 : ℝ) ^ m) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]
        have : (2 : ℝ) ^ m / (256 / 81 : ℝ) ^ m = (81 / 128 : ℝ) ^ m := by
          rw [← div_pow]; norm_num
        calc (2 : ℝ) ^ m * (C4 / (256 / 81 : ℝ) ^ m) = C4 * ((2 : ℝ) ^ m / (256 / 81 : ℝ) ^ m) := by ring
          _ = C4 * (81 / 128 : ℝ) ^ m := by rw [this]

lemma P_goodSet_compl : P goodSetᶜ = 0 := by
  have hcompl : goodSetᶜ = limsup badSet atTop := by
    ext ω
    simp only [goodSet, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall,
      not_not, limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
      Set.mem_iInter, Set.mem_iUnion]
  rw [hcompl]
  refine measure_limsup_atTop_eq_zero ?_
  have hsum : Summable (fun m : ℕ => (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) * (81 / 128 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∑' m, P (badSet m) ≤
      ∑' m, ENNReal.ofReal ((∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) * (81 / 128 : ℝ) ^ m) :=
    ENNReal.tsum_le_tsum P_badSet_le
  have hne : ∑' m, ENNReal.ofReal ((∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) * (81 / 128 : ℝ) ^ m) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (integral_nonneg fun x => by positivity) (by positivity)) hsum]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hne hle

lemma ae_goodSet : ∀ᵐ ω ∂P, ω ∈ goodSet :=
  ae_iff.mpr P_goodSet_compl

noncomputable def baseMap (ω : Ω) : ContinuousMap Time (Fin 1 → ℝ) :=
  ⟨fun t _ => ω none * t.1, by fun_prop⟩

noncomputable def layerMap (m : ℕ) (ω : Ω) : ContinuousMap Time (Fin 1 → ℝ) :=
  ⟨fun t _ => ∑ j : Fin (2 ^ m), ω (some ⟨m, j⟩) * tent m j.1 t.1, by
    refine continuous_pi fun _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul ((tent_continuous m j.1).comp continuous_subtype_val)⟩

lemma norm_layerMap_le {m : ℕ} {ω : Ω} (hω : ω ∉ badSet m) :
    ‖layerMap m ω‖ ≤ (1 / 2 : ℝ) * (2 * Real.sqrt 2 / 3) ^ m := by
  have hall : ∀ j : Fin (2 ^ m), |ω (some ⟨m, j⟩)| ≤ (4 / 3 : ℝ) ^ m := by
    intro j
    by_contra hlt
    exact hω ⟨j, le_of_lt (not_le.mp hlt)⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro _
  dsimp only [layerMap, ContinuousMap.coe_mk]
  rw [Real.norm_eq_abs]
  have hrhs : (Real.sqrt 2) ^ m / 2 ^ (m + 1) * (4 / 3 : ℝ) ^ m =
      (1 / 2 : ℝ) * (2 * Real.sqrt 2 / 3) ^ m := by
    rw [pow_succ, div_pow, div_pow, mul_pow]
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rw [h4]
    have : (2 : ℝ) ^ m ≠ 0 := by positivity
    have : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [← hrhs]
  by_cases hex : ∃ j₀ : Fin (2 ^ m), tent m j₀.1 t.1 ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · rw [abs_mul]
      calc |ω (some ⟨m, j₀⟩)| * |tent m j₀.1 t.1|
          ≤ (4 / 3 : ℝ) ^ m * ((Real.sqrt 2) ^ m / 2 ^ (m + 1)) :=
            mul_le_mul (hall j₀) (tent_abs_le m j₀.1 t.1) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt 2) ^ m / 2 ^ (m + 1) * (4 / 3 : ℝ) ^ m := mul_comm _ _
    · intro j _ hjne
      have htz : tent m j.1 t.1 = 0 := by
        by_contra hnz
        exact hjne (Fin.ext (tent_unique_support hnz hj₀))
      rw [htz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · push Not at hex
    simp only [hex, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity

lemma summable_layerMap {ω : Ω} (hω : ω ∈ goodSet) :
    Summable (fun m => layerMap m ω) := by
  refine Summable.of_norm ?_
  obtain ⟨M, hM⟩ := Set.mem_iUnion.mp hω
  have hM' : ∀ m ≥ M, ω ∉ badSet m := by
    intro m hm
    have := Set.mem_iInter.mp hM m
    exact Set.mem_iInter.mp this hm
  have hlt : 2 * Real.sqrt 2 / 3 < 1 := by
    have h8 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) * (2 * Real.sqrt 2 / 3) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
  rw [← summable_nat_add_iff M] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  exact norm_layerMap_le (hM' (n + M) (Nat.le_add_left M n))

noncomputable def BM (M : ℕ) (ω : Ω) : Paths 1 :=
  ⟨baseMap ω + ∑ m ∈ Finset.range M, layerMap m ω, by
    ext i
    simp [baseMap, layerMap, tent_at_zero]⟩

noncomputable def zeroPath : Paths 1 :=
  ⟨0, by ext i; rfl⟩

noncomputable def B (ω : Ω) : Paths 1 :=
  if h : ω ∈ goodSet then
    ⟨baseMap ω + ∑' m, layerMap m ω, by
      ext i
      have hhs := (summable_layerMap h).hasSum
      have hcont : Continuous (fun f : ContinuousMap Time (Fin 1 → ℝ) =>
          f ⟨0, le_rfl, zero_le_one⟩ i) :=
        (continuous_apply i).comp (continuous_eval_const _)
      have hev : (∑' m, layerMap m ω) ⟨0, le_rfl, zero_le_one⟩ i =
          ∑' m, (layerMap m ω) ⟨0, le_rfl, zero_le_one⟩ i := by
        exact (hhs.map (AddMonoidHom.mk' (fun f : ContinuousMap Time (Fin 1 → ℝ) =>
          f ⟨0, le_rfl, zero_le_one⟩ i) (fun _ _ => rfl)) hcont).tsum_eq.symm
      change (baseMap ω) ⟨0, le_rfl, zero_le_one⟩ i +
          (∑' m, layerMap m ω) ⟨0, le_rfl, zero_le_one⟩ i = 0
      rw [hev]
      simp [baseMap, layerMap, tent_at_zero]⟩
  else
    zeroPath

lemma tendsto_BM_of_good {ω : Ω} (hω : ω ∈ goodSet) :
    Tendsto (fun M => BM M ω) atTop (𝓝 (B ω)) := by
  rw [tendsto_subtype_rng]
  have hBval : (B ω).1 = baseMap ω + ∑' m, layerMap m ω := by simp [B, hω]
  rw [hBval]
  exact tendsto_const_nhds.add (summable_layerMap hω).hasSum.tendsto_sum_nat

lemma measurable_BM (M : ℕ) : Measurable (BM M) := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  let g : Ω → (idxFinset M → ℝ) := fun ω i => ω i.1
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
  let ephi (idx : Idx) : ContinuousMap Time (Fin 1 → ℝ) :=
    ⟨fun t _ => phi idx t.1, by
      cases idx with
      | none => exact continuous_pi fun _ => continuous_subtype_val
      | some mj => exact continuous_pi fun _ => (tent_continuous mj.1 mj.2.1).comp continuous_subtype_val⟩
  let F : (idxFinset M → ℝ) → Paths 1 := fun x =>
    ⟨∑ i : idxFinset M, x i • ephi i.1, by
      ext j
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      cases hi : i.1 with
      | none => simp [ephi, phi]
      | some mj => simp [ephi, phi, tent_at_zero]⟩
  have hF_cont : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).smul continuous_const
  have hBM_eq : BM M = F ∘ g := by
    ext ω t j
    simp only [Function.comp_apply, F, g, BM, baseMap, layerMap, ephi,
      ContinuousMap.coe_add, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      ContinuousMap.coe_mk, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort (idxFinset M) (fun idx => ω idx * phi idx t.1)]
    have hnone : none ∉ (Finset.range M).biUnion (fun m =>
        (Finset.univ : Finset (Fin (2 ^ m))).map (idxEmbed m)) := by
      simp [idxEmbed]
    rw [idxFinset, Finset.sum_insert hnone]
    congr 1
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_map]
      rfl
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [idxEmbed, Finset.mem_map, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨j₁, rfl⟩
      rcases hx2 with ⟨j₂, hj⟩
      exact hne (congrArg Sigma.fst (Option.some.inj hj)).symm
  rw [hBM_eq]
  exact hF_cont.measurable.comp hg

lemma measurable_B : Measurable B := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  let BM' : ℕ → Ω → Paths 1 := fun M ω => if ω ∈ goodSet then BM M ω else zeroPath
  have hBM' : ∀ M, Measurable (BM' M) := fun M =>
    Measurable.ite measurableSet_goodSet (measurable_BM M) measurable_const
  refine measurable_of_tendsto_metrizable hBM' (tendsto_pi_nhds.mpr fun ω => ?_)
  by_cases hω : ω ∈ goodSet
  · simpa only [BM', if_pos hω] using tendsto_BM_of_good hω
  · simp only [BM', B, if_neg hω, dif_neg hω]
    exact tendsto_const_nhds

noncomputable def μBM : Measure (Paths 1) := P.map B

lemma isProbabilityMeasure_μBM : IsProbabilityMeasure μBM :=
  Measure.isProbabilityMeasure_map measurable_B.aemeasurable

lemma posDef_const_fin1 {c : ℝ} (hc : 0 < c) :
    (Matrix.of (fun (_ _ : Fin 1) => c)).PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; simp
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      exact Finsupp.ext fun i => by rw [Fin.eq_zero i]; exact h0
    have hsupp : x.support = {0} := by
      ext i
      rw [Finsupp.mem_support_iff, Finset.mem_singleton, Fin.eq_zero i]
      exact iff_of_true hx0 rfl
    simp only [Finsupp.sum, hsupp, Finset.sum_singleton, star_trivial, Matrix.of_apply]
    have : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith

lemma eval_paths_continuous (t : Time) (j : Fin 1) :
    Continuous (fun p : Paths 1 => p.val t j) :=
  (continuous_apply j).comp ((continuous_eval_const t).comp continuous_subtype_val)

lemma map_linear_μBM (k : ℕ) (t : Fin k → Time) (a : Fin k → Fin 1 → ℝ) :
    Measure.map (fun p : Paths 1 =>
      ∑ i : Fin k, ∑ j : Fin 1, a i j * p.val (t i) j) μBM =
    gaussianReal 0
      (Real.toNNReal (∑ i : Fin k, ∑ l : Fin k,
        min (t i : ℝ) (t l : ℝ) *
          (∑ j : Fin 1, ∑ h : Fin 1, a i j * (1 : ℝ) * a l h))) := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  have : IsProbabilityMeasure μBM := isProbabilityMeasure_μBM
  let L : Paths 1 → ℝ := fun p => ∑ i : Fin k, ∑ j : Fin 1, a i j * p.val (t i) j
  have hL_cont : Continuous L := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (eval_paths_continuous (t i) j)
  have hL_meas : Measurable L := hL_cont.measurable
  change μBM.map L = _
  rw [μBM, Measure.map_map hL_meas measurable_B]
  set V : ℝ := ∑ i : Fin k, ∑ l : Fin k,
    min (t i : ℝ) (t l : ℝ) * (∑ j : Fin 1, ∑ h : Fin 1, a i j * (1 : ℝ) * a l h)
  have hV_simp : V = ∑ i : Fin k, ∑ l : Fin k, min (t i : ℝ) (t l : ℝ) * (a i 0 * a l 0) := by
    simp [V]
  let c : Idx → ℝ := fun idx => ∑ i : Fin k, a i 0 * phi idx (t i).1
  let VM : ℕ → ℝ := fun M => ∑ idx ∈ idxFinset M, (c idx) ^ 2
  have hVM_eq : ∀ M, VM M = ∑ i : Fin k, ∑ l : Fin k, Cdyad M (t i).1 (t l).1 * (a i 0 * a l 0) := by
    intro M
    calc VM M
        = ∑ idx ∈ idxFinset M, (∑ i : Fin k, a i 0 * phi idx (t i).1) *
            (∑ l : Fin k, a l 0 * phi idx (t l).1) := by
          refine Finset.sum_congr rfl fun idx _ => sq _
      _ = ∑ idx ∈ idxFinset M, ∑ i : Fin k, ∑ l : Fin k,
            (a i 0 * a l 0) * (phi idx (t i).1 * phi idx (t l).1) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ i : Fin k, ∑ l : Fin k,
            (a i 0 * a l 0) * ∑ idx ∈ idxFinset M, phi idx (t i).1 * phi idx (t l).1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin k, ∑ l : Fin k, Cdyad M (t i).1 (t l).1 * (a i 0 * a l 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [sum_idxFinset_phi M (t i).2.1 (t i).2.2 (t l).2.1 (t l).2.2, mul_comm]
  have hVM_tendsto : Tendsto VM atTop (𝓝 V) := by
    rw [hV_simp, show VM = fun M => ∑ i : Fin k, ∑ l : Fin k, Cdyad M (t i).1 (t l).1 * (a i 0 * a l 0) from funext hVM_eq]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => ?_
    exact (tendsto_Cdyad (t i).2.1 (t i).2.2 (t l).2.1 (t l).2.2).mul_const _
  have hV_nonneg : 0 ≤ V :=
    ge_of_tendsto' hVM_tendsto fun M => Finset.sum_nonneg fun idx _ => sq_nonneg _
  have hchar_BM : ∀ M u,
      charFun (P.map (L ∘ BM M)) u = Complex.exp (-(↑(VM M) * ↑u ^ 2 / 2)) := by
    intro M u
    have hLBM : L ∘ BM M = fun ω => ∑ idx ∈ idxFinset M, c idx * ω idx := by
      ext ω
      simp only [Function.comp_apply, L, Fin.sum_univ_one, BM, baseMap, layerMap,
        ContinuousMap.coe_add, ContinuousMap.coe_sum, ContinuousMap.coe_mk,
        Pi.add_apply, Finset.sum_apply]
      have hnone : none ∉ (Finset.range M).biUnion (fun m =>
          (Finset.univ : Finset (Fin (2 ^ m))).map (idxEmbed m)) := by simp [idxEmbed]
      have h1 : ∀ i : Fin k, a i 0 * (ω none * (t i).1 +
          ∑ m ∈ Finset.range M, ∑ j : Fin (2 ^ m), ω (some ⟨m, j⟩) * tent m j.1 (t i).1) =
          ∑ idx ∈ idxFinset M, a i 0 * phi idx (t i).1 * ω idx := by
        intro i
        rw [idxFinset, Finset.sum_insert hnone, Finset.sum_biUnion]
        · simp only [mul_add, Finset.mul_sum]
          congr 1
          · dsimp only [phi]; ring
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => ?_
            change a i 0 * (ω (some ⟨m, j⟩) * tent m j.1 (t i).1) =
              a i 0 * tent m j.1 (t i).1 * ω (some ⟨m, j⟩)
            ring
        · intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [idxEmbed, Finset.mem_map, Finset.mem_univ, true_and] at hx1 hx2
          rcases hx1 with ⟨j₁, rfl⟩
          rcases hx2 with ⟨j₂, hj⟩
          exact hne (congrArg Sigma.fst (Option.some.inj hj)).symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.sum_mul]
    rw [hLBM]
    have hind : iIndepFun (fun idx (ω : Ω) => c idx * ω idx) P :=
      iIndepFun_infinitePi (X := fun idx x => c idx * x) (fun idx => measurable_const.mul measurable_id)
    have hprod := (hind.restrict (idxFinset M)).charFun_map_fun_finsetSum_eq_prod
      (fun idx _ => (measurable_const.mul (measurable_pi_apply idx)).aemeasurable)
    have hpu := congrFun hprod u
    simp only [Finset.prod_apply] at hpu
    change charFun (P.map (fun ω : Ω => ∑ idx ∈ idxFinset M, c idx * ω idx)) u =
      ∏ idx ∈ idxFinset M, charFun (P.map (fun ω : Ω => c idx * ω idx)) u at hpu
    rw [hpu]
    have hterm : ∀ idx : Idx,
        charFun (P.map (fun ω : Ω => c idx * ω idx)) u =
          Complex.exp (-((↑(c idx) ^ 2 * ↑u ^ 2) / 2)) := by
      intro idx
      rw [charFun_map_mul_comp (measurable_pi_apply idx).aemeasurable,
          P_map_eval, charFun_gaussianReal]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul, Complex.ofReal_mul]
      ring
    simp_rw [hterm]
    rw [← Complex.exp_sum]
    congr 1
    simp only [VM, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_neg_distrib,
      Finset.sum_div, Finset.sum_mul]
  have : IsProbabilityMeasure (P.map (L ∘ B)) :=
    Measure.isProbabilityMeasure_map (hL_meas.comp measurable_B).aemeasurable
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have hlhs : Tendsto (fun M => charFun (P.map (L ∘ BM M)) u) atTop (𝓝 (charFun (P.map (L ∘ B)) u)) := by
    have hrew : ∀ M, charFun (P.map (L ∘ BM M)) u =
        ∫ ω, Complex.exp (↑u * ↑(L (BM M ω)) * Complex.I) ∂P := by
      intro M
      rw [charFun_apply_real, integral_map (hL_meas.comp (measurable_BM M)).aemeasurable]
      · simp [Function.comp_apply]
      · exact Continuous.aestronglyMeasurable (by fun_prop)
    have hrewB : charFun (P.map (L ∘ B)) u =
        ∫ ω, Complex.exp (↑u * ↑(L (B ω)) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hL_meas.comp measurable_B).aemeasurable]
      · simp [Function.comp_apply]
      · exact Continuous.aestronglyMeasurable (by fun_prop)
    simp_rw [hrew]
    rw [hrewB]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro M
      refine Measurable.aestronglyMeasurable ?_
      have hm1 : Measurable (fun ω => L (BM M ω)) := hL_meas.comp (measurable_BM M)
      exact (Complex.continuous_exp.measurable.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).measurable.comp hm1))
    · intro M
      refine ae_of_all _ fun ω => ?_
      have : ↑u * ↑(L (BM M ω)) * Complex.I = ↑(u * L (BM M ω)) * Complex.I := by push_cast; rfl
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_goodSet] with ω hω
      have hconv : Tendsto (fun M => L (BM M ω)) atTop (𝓝 (L (B ω))) :=
        (hL_cont.tendsto (B ω)).comp (tendsto_BM_of_good hω)
      exact (Complex.continuous_exp.tendsto _).comp
        (((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hconv)).mul
          tendsto_const_nhds))
  have hrhs : Tendsto (fun M => charFun (P.map (L ∘ BM M)) u) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal V)) u)) := by
    simp_rw [hchar_BM]
    rw [charFun_gaussianReal]
    have hto : (Real.toNNReal V : ℝ) = V := Real.coe_toNNReal V hV_nonneg
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hto]
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hVM_tendsto).mul
        tendsto_const_nhds).div_const 2).neg
  exact tendsto_nhds_unique hlhs hrhs

lemma brownianLaw_μBM : BrownianLaw μBM :=
  ⟨isProbabilityMeasure_μBM, Matrix.of (fun _ _ => (1 : ℝ)), posDef_const_fin1 zero_lt_one,
    map_linear_μBM⟩

noncomputable def scale2 (p : Paths 1) : Paths 1 :=
  ⟨(2 : ℝ) • p.val, by ext i; simp [p.2]⟩

lemma measurable_scale2 : Measurable scale2 := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  have hcont : Continuous scale2 :=
    ((continuous_const_smul (2 : ℝ)).comp continuous_subtype_val).subtype_mk _
  exact hcont.measurable

noncomputable def νBM : Measure (Paths 1) := μBM.map scale2

lemma brownianLaw_νBM : BrownianLaw νBM := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  have : IsProbabilityMeasure μBM := isProbabilityMeasure_μBM
  have : IsProbabilityMeasure νBM := Measure.isProbabilityMeasure_map measurable_scale2.aemeasurable
  refine ⟨inferInstance, Matrix.of (fun _ _ => (4 : ℝ)), posDef_const_fin1 (by norm_num), ?_⟩
  intro k t a
  let L : Paths 1 → ℝ := fun p => ∑ i : Fin k, ∑ j : Fin 1, a i j * p.val (t i) j
  have hL_meas : Measurable L := by
    have hcont : Continuous L := continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (eval_paths_continuous (t i) j)
    exact hcont.measurable
  change νBM.map L = _
  rw [νBM, Measure.map_map hL_meas measurable_scale2]
  have hcomp : L ∘ scale2 = fun p : Paths 1 =>
      ∑ i : Fin k, ∑ j : Fin 1, (2 * a i j) * p.val (t i) j := by
    ext p
    simp only [Function.comp_apply, L, scale2, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcomp, map_linear_μBM k t (fun i j => 2 * a i j)]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [Fin.sum_univ_one, Matrix.of_apply]
  ring

noncomputable def dyadPt (m k : ℕ) (hk : k ≤ 2 ^ m) : Time :=
  ⟨(k : ℝ) / (2 : ℝ) ^ m, by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hk⟩

noncomputable def Dmr (m : ℕ) (r : Fin (2 ^ m)) (p : Paths 1) : ℝ :=
  p.val (dyadPt (m + 1) (2 * r.1 + 1) (by rw [pow_succ]; omega)) 0 -
    (p.val (dyadPt m r.1 (le_of_lt r.2)) 0 +
     p.val (dyadPt m (r.1 + 1) r.2) 0) / 2

lemma continuous_Dmr (m : ℕ) (r : Fin (2 ^ m)) : Continuous (Dmr m r) := by
  unfold Dmr
  exact (eval_paths_continuous _ 0).sub
    (((eval_paths_continuous _ 0).add (eval_paths_continuous _ 0)).div_const 2)

lemma Dmr_scale2 (m : ℕ) (r : Fin (2 ^ m)) (p : Paths 1) :
    Dmr m r (scale2 p) = 2 * Dmr m r p := by
  simp only [Dmr, scale2, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma Dmr_BM_of_gt {m M : ℕ} (hM : m < M) (r : Fin (2 ^ m)) (ω : Ω) :
    Dmr m r (BM M ω) = (Real.sqrt 2) ^ m / 2 ^ (m + 1) * ω (some ⟨m, r⟩) := by
  simp only [Dmr, BM, baseMap, layerMap, dyadPt, ContinuousMap.coe_add, ContinuousMap.coe_sum,
    ContinuousMap.coe_mk, Pi.add_apply, Finset.sum_apply]
  have hbase : ω none * (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) -
      (ω none * ((r.1 : ℝ) / (2 : ℝ) ^ m) + ω none * (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2 = 0 := by
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ]; push_cast; field_simp; ring
  have hlin : (ω none * (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) +
      ∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n),
        ω (some ⟨n, j⟩) * tent n j.1 (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1))) -
      ((ω none * ((r.1 : ℝ) / (2 : ℝ) ^ m) +
        ∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n),
          ω (some ⟨n, j⟩) * tent n j.1 ((r.1 : ℝ) / (2 : ℝ) ^ m)) +
       (ω none * (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) +
        ∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n),
          ω (some ⟨n, j⟩) * tent n j.1 (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))) / 2 =
      ∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n), ω (some ⟨n, j⟩) *
        (tent n j.1 (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) -
          (tent n j.1 ((r.1 : ℝ) / (2 : ℝ) ^ m) +
           tent n j.1 (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2) := by
    have hsum_combine :
        (∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n),
          ω (some ⟨n, j⟩) * tent n j.1 (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1))) -
        ((∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n),
          ω (some ⟨n, j⟩) * tent n j.1 ((r.1 : ℝ) / (2 : ℝ) ^ m)) +
         (∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n),
          ω (some ⟨n, j⟩) * tent n j.1 (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))) / 2 =
        ∑ n ∈ Finset.range M, ∑ j : Fin (2 ^ n), ω (some ⟨n, j⟩) *
          (tent n j.1 (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) -
            (tent n j.1 ((r.1 : ℝ) / (2 : ℝ) ^ m) +
             tent n j.1 (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hlin, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single r]
    · have hl : tent m r.1 ((r.1 : ℝ) / (2 : ℝ) ^ m) = 0 := by
        apply tent_eq_zero_at_nat (k := r.1)
        have : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      have hr : tent m r.1 (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) = 0 := by
        apply tent_eq_zero_at_nat (k := r.1 + 1)
        have : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      rw [tent_at_mid, hl, hr]
      ring
    · intro j _ hjne
      have hne : j.1 ≠ r.1 := fun h => hjne (Fin.ext h)
      have hm0 : tent m j.1 (((2 * r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) = 0 :=
        tent_at_mid_ne hne
      have hl0 : tent m j.1 ((r.1 : ℝ) / (2 : ℝ) ^ m) = 0 := by
        apply tent_eq_zero_at_nat (k := r.1)
        have : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      have hr0 : tent m j.1 (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) = 0 := by
        apply tent_eq_zero_at_nat (k := r.1 + 1)
        have : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      rw [hm0, hl0, hr0]; ring
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro n _ hnm
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · rw [tent_mid_zero_of_lt hlt, mul_zero]
    · rw [tent_mid_zero_of_gt hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hM) h

lemma Dmr_B_of_good {m : ℕ} {r : Fin (2 ^ m)} {ω : Ω} (hω : ω ∈ goodSet) :
    Dmr m r (B ω) = (Real.sqrt 2) ^ m / 2 ^ (m + 1) * ω (some ⟨m, r⟩) := by
  have h1 : Tendsto (fun M => Dmr m r (BM M ω)) atTop (𝓝 (Dmr m r (B ω))) :=
    ((continuous_Dmr m r).tendsto (B ω)).comp (tendsto_BM_of_good hω)
  have h2 : Tendsto (fun M => Dmr m r (BM M ω)) atTop
      (𝓝 ((Real.sqrt 2) ^ m / 2 ^ (m + 1) * ω (some ⟨m, r⟩))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop m] with M hM
    exact (Dmr_BM_of_gt hM r ω).symm
  exact tendsto_nhds_unique h1 h2

noncomputable def Tm (m : ℕ) (p : Paths 1) : ℝ :=
  4 * ∑ r : Fin (2 ^ m), (Dmr m r p) ^ 2

lemma continuous_Tm (m : ℕ) : Continuous (Tm m) := by
  unfold Tm
  exact continuous_const.mul (continuous_finsetSum _ fun r _ => (continuous_Dmr m r).pow 2)

lemma Tm_scale2 (m : ℕ) (p : Paths 1) : Tm m (scale2 p) = 4 * Tm m p := by
  unfold Tm
  simp_rw [Dmr_scale2, mul_pow]
  rw [← Finset.mul_sum]
  ring

lemma Tm_B_of_good {m : ℕ} {ω : Ω} (hω : ω ∈ goodSet) :
    Tm m (B ω) = (1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m), (ω (some ⟨m, r⟩)) ^ 2 := by
  unfold Tm
  simp_rw [Dmr_B_of_good hω, mul_pow]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hsq : ((Real.sqrt 2) ^ m) ^ 2 = (2 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_pow, hsq, pow_succ]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
  ring

noncomputable def C2 : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1

lemma C2_nonneg : 0 ≤ C2 := integral_nonneg fun _ => sq_nonneg _

lemma integrable_sq_sub_one_sq_gaussian :
    Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have h : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
    ext x; ring
  rw [h]
  exact (integrable_pow_four_gaussian.sub (integrable_sq_gaussian.const_mul 2)).add
    (integrable_const 1)

lemma integral_Tm_B_sub_one_sq (m : ℕ) :
    Integrable (fun ω => (Tm m (B ω) - 1) ^ 2) P ∧
      ∫ ω, (Tm m (B ω) - 1) ^ 2 ∂P = C2 / (2 : ℝ) ^ m := by
  let Z : Fin (2 ^ m) → Ω → ℝ := fun r ω => (ω (some ⟨m, r⟩)) ^ 2 - 1
  have hZ_meas : ∀ r, Measurable (Z r) := fun r =>
    ((measurable_pi_apply _).pow_const 2).sub measurable_const
  have hZ_int : ∀ r, Integrable (Z r) P := by
    intro r
    have h1 : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) :=
      integrable_sq_gaussian.sub (integrable_const 1)
    have hmap : P.map (fun ω : Ω => ω (some ⟨m, r⟩)) = gaussianReal 0 1 :=
      P_map_eval _
    rw [← hmap] at h1
    exact h1.comp_measurable (measurable_pi_apply _)
  have hZ_sq_int : ∀ r, Integrable (fun ω => (Z r ω) ^ 2) P := by
    intro r
    have h1 := integrable_sq_sub_one_sq_gaussian
    have hmap : P.map (fun ω : Ω => ω (some ⟨m, r⟩)) = gaussianReal 0 1 :=
      P_map_eval _
    rw [← hmap] at h1
    exact h1.comp_measurable (measurable_pi_apply _)
  have hZ_mean : ∀ r, ∫ ω, Z r ω ∂P = 0 := by
    intro r
    have h1 : ∫ ω, Z r ω ∂P = ∫ x : ℝ, (x ^ 2 - 1) ∂(P.map (fun ω : Ω => ω (some ⟨m, r⟩))) := by
      rw [integral_map (measurable_pi_apply _).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [h1, P_map_eval, integral_sub integrable_sq_gaussian (integrable_const 1),
        integral_sq_gaussian, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_sq_mean : ∀ r, ∫ ω, (Z r ω) ^ 2 ∂P = C2 := by
    intro r
    have h1 : ∫ ω, (Z r ω) ^ 2 ∂P =
        ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(P.map (fun ω : Ω => ω (some ⟨m, r⟩))) := by
      rw [integral_map (measurable_pi_apply _).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [h1, P_map_eval]
    rfl
  have hZ_prod_int : ∀ r s, Integrable (fun ω => Z r ω * Z s ω) P := by
    intro r s
    refine Integrable.mono' (((hZ_sq_int r).add (hZ_sq_int s)).div_const 2)
      ((hZ_meas r).mul (hZ_meas s)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have h1 : 0 ≤ (Z r ω - Z s ω) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (Z r ω + Z s ω) ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hZ_prod_mean : ∀ r s, r ≠ s → ∫ ω, Z r ω * Z s ω ∂P = 0 := by
    intro r s hrs
    have hind_all : iIndepFun (fun (idx : Idx) (ω : Ω) => (ω idx) ^ 2 - 1) P :=
      iIndepFun_infinitePi (X := fun _ x => x ^ 2 - 1)
        (fun _ => (measurable_id.pow_const 2).sub measurable_const)
    have hne : (some ⟨m, r⟩ : Idx) ≠ some ⟨m, s⟩ := by
      intro h
      exact hrs (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)
    have hind : IndepFun (Z r) (Z s) P := hind_all.indepFun hne
    have hmul := hind.integral_mul_eq_mul_integral
      (hZ_meas r).aestronglyMeasurable (hZ_meas s).aestronglyMeasurable
    change ∫ ω, Z r ω * Z s ω ∂P = (∫ ω, Z r ω ∂P) * (∫ ω, Z s ω ∂P) at hmul
    rw [hmul, hZ_mean r, zero_mul]
  have hae : (fun ω => (Tm m (B ω) - 1) ^ 2) =ᵐ[P]
      (fun ω => (1 / (2 : ℝ) ^ m) ^ 2 * ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), Z r ω * Z s ω) := by
    filter_upwards [ae_goodSet] with ω hω
    rw [Tm_B_of_good hω]
    have hsub : (1 / (2 : ℝ) ^ m) * (∑ r : Fin (2 ^ m), (ω (some ⟨m, r⟩)) ^ 2) - 1 =
        (1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m), Z r ω := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hsub, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  have hint_rhs : Integrable
      (fun ω => (1 / (2 : ℝ) ^ m) ^ 2 * ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), Z r ω * Z s ω) P := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hZ_prod_int r s
  refine ⟨hint_rhs.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hZ_prod_int r s]
  have hinner : ∀ r : Fin (2 ^ m),
      ∫ ω, (∑ s : Fin (2 ^ m), Z r ω * Z s ω) ∂P = C2 := by
    intro r
    rw [integral_finsetSum _ fun s _ => hZ_prod_int r s]
    rw [Finset.sum_eq_single r]
    · simp_rw [← sq]; exact hZ_sq_mean r
    · intro s _ hsr; exact hZ_prod_mean r s hsr.symm
    · intro h; exact absurd (Finset.mem_univ r) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp

def eventE : Set (Paths 1) :=
  ⋃ M : ℕ, ⋂ m ≥ M, {p : Paths 1 | Tm m p ≤ 2}

lemma measurableSet_eventE : MeasurableSet eventE := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  refine MeasurableSet.iUnion fun _ => MeasurableSet.biInter (Set.to_countable _) fun m _ => ?_
  exact measurableSet_le (continuous_Tm m).measurable measurable_const

lemma μBM_eventE_compl_eq_zero : μBM eventEᶜ = 0 := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  have hcompl : eventEᶜ = limsup (fun m : ℕ => {p : Paths 1 | 2 < Tm m p}) atTop := by
    ext p
    simp only [eventE, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
      not_exists, not_forall, not_le, limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter,
      Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
  rw [hcompl]
  refine measure_limsup_atTop_eq_zero ?_
  have hbound : ∀ m : ℕ, μBM {p : Paths 1 | 2 < Tm m p} ≤ ENNReal.ofReal (C2 * (1 / 2 : ℝ) ^ m) := by
    intro m
    have hm_set : MeasurableSet {p : Paths 1 | 2 < Tm m p} :=
      measurableSet_lt measurable_const (continuous_Tm m).measurable
    rw [μBM, Measure.map_apply measurable_B hm_set]
    have hsub : B ⁻¹' {p : Paths 1 | 2 < Tm m p} ⊆ {ω : Ω | 1 ≤ (Tm m (B ω) - 1) ^ 2} := by
      intro ω hω
      change 2 < Tm m (B ω) at hω
      change 1 ≤ (Tm m (B ω) - 1) ^ 2
      nlinarith
    have ⟨hint, hval⟩ := integral_Tm_B_sub_one_sq m
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint 1
    rw [one_mul, hval] at hmk
    calc P (B ⁻¹' {p : Paths 1 | 2 < Tm m p})
        ≤ P {ω : Ω | 1 ≤ (Tm m (B ω) - 1) ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω : Ω | 1 ≤ (Tm m (B ω) - 1) ^ 2}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C2 / (2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal hmk
      _ = ENNReal.ofReal (C2 * (1 / 2 : ℝ) ^ m) := by rw [one_div_pow]; ring_nf
  have hsum : Summable (fun m : ℕ => C2 * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C2
  have hne : ∑' m, ENNReal.ofReal (C2 * (1 / 2 : ℝ) ^ m) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg C2_nonneg (by positivity)) hsum]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hne (ENNReal.tsum_le_tsum hbound)

lemma μBM_eventE_ne_zero : μBM eventE ≠ 0 := by
  have : IsProbabilityMeasure μBM := isProbabilityMeasure_μBM
  have h1 : μBM eventE = 1 := by
    have := prob_compl_eq_zero_iff (μ := μBM) measurableSet_eventE
    exact this.mp μBM_eventE_compl_eq_zero
  rw [h1]
  exact one_ne_zero

lemma νBM_eventE_eq_zero : νBM eventE = 0 := by
  have : BorelSpace (Paths 1) := ⟨rfl⟩
  rw [νBM, Measure.map_apply measurable_scale2 measurableSet_eventE]
  have hpre : scale2 ⁻¹' eventE = ⋃ M : ℕ, ⋂ m ≥ M, {p : Paths 1 | Tm m p ≤ 1 / 2} := by
    ext p
    simp only [Set.mem_preimage, eventE, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, Tm_scale2]
    constructor <;> rintro ⟨M, hM⟩ <;> exact ⟨M, fun m hm => by linarith [hM m hm]⟩
  rw [hpre, measure_iUnion_null_iff]
  intro M
  have hle : ∀ m ≥ M, μBM (⋂ k ≥ M, {p : Paths 1 | Tm k p ≤ 1 / 2}) ≤
      ENNReal.ofReal (4 * C2 * (1 / 2 : ℝ) ^ m) := by
    intro m hm
    have hm_set : MeasurableSet {p : Paths 1 | Tm m p ≤ 1 / 2} :=
      measurableSet_le (continuous_Tm m).measurable measurable_const
    have hsub1 : (⋂ k ≥ M, {p : Paths 1 | Tm k p ≤ 1 / 2}) ⊆ {p : Paths 1 | Tm m p ≤ 1 / 2} :=
      Set.biInter_subset_of_mem hm
    have hsub2 : B ⁻¹' {p : Paths 1 | Tm m p ≤ 1 / 2} ⊆ {ω : Ω | (1 / 4 : ℝ) ≤ (Tm m (B ω) - 1) ^ 2} := by
      intro ω hω
      change Tm m (B ω) ≤ 1 / 2 at hω
      change (1 / 4 : ℝ) ≤ (Tm m (B ω) - 1) ^ 2
      nlinarith
    have ⟨hint, hval⟩ := integral_Tm_B_sub_one_sq m
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint (1 / 4)
    rw [hval] at hmk
    have hreal : P.real {ω : Ω | (1 / 4 : ℝ) ≤ (Tm m (B ω) - 1) ^ 2} ≤ 4 * C2 * (1 / 2 : ℝ) ^ m := by
      rw [one_div_pow]
      have : 4 * C2 * (1 / (2 : ℝ) ^ m) = 4 * (C2 / (2 : ℝ) ^ m) := by ring
      linarith
    calc μBM (⋂ k ≥ M, {p : Paths 1 | Tm k p ≤ 1 / 2})
        ≤ μBM {p : Paths 1 | Tm m p ≤ 1 / 2} := measure_mono hsub1
      _ = P (B ⁻¹' {p : Paths 1 | Tm m p ≤ 1 / 2}) := by
          rw [μBM, Measure.map_apply measurable_B hm_set]
      _ ≤ P {ω : Ω | (1 / 4 : ℝ) ≤ (Tm m (B ω) - 1) ^ 2} := measure_mono hsub2
      _ = ENNReal.ofReal (P.real {ω : Ω | (1 / 4 : ℝ) ≤ (Tm m (B ω) - 1) ^ 2}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (4 * C2 * (1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal hreal
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (4 * C2 * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ => 4 * C2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * C2)
    have hcomp : Tendsto (fun m : ℕ => ENNReal.ofReal (4 * C2 * (1 / 2 : ℝ) ^ m)) atTop
        (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rwa [ENNReal.ofReal_zero] at hcomp
  exact le_antisymm
    (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨M, hle⟩))
    bot_le

end OMA.P_mo_196500

theorem OMA.solution : type_of% @OMA.S_mo_196500.main := by
  intro h
  have heq := h 1 zero_lt_one OMA.P_mo_196500.μBM OMA.P_mo_196500.νBM
    OMA.P_mo_196500.brownianLaw_μBM OMA.P_mo_196500.brownianLaw_νBM
    OMA.P_mo_196500.eventE OMA.P_mo_196500.measurableSet_eventE
  exact OMA.P_mo_196500.μBM_eventE_ne_zero (heq.mpr OMA.P_mo_196500.νBM_eventE_eq_zero)
