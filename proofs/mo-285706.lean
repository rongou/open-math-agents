import OMAStatements.S_mo_285706

namespace OrliczConcavificationProof

open OMA.S_mo_285706
open Set

private theorem orlicz_scale {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : M (a * t) ≤ a * M t := by
  have h := hM.convex.2 (mem_univ t) (mem_univ (0 : ℝ)) ha
    (sub_nonneg.mpr ha') (show a + (1 - a) = 1 by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero, hM.zero] using h

private theorem orlicz_mono {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : M s ≤ M t := by
  by_cases ht : t = 0
  · have hs' : s = 0 := by linarith
    rw [hs', ht]
  · have ht' : 0 < t := lt_of_le_of_ne (hs.trans hst) (Ne.symm ht)
    have ha : s / t ≤ 1 := (div_le_one ht').2 hst
    have h := orlicz_scale hM (div_nonneg hs ht'.le) ha (t := t)
    rw [div_mul_cancel₀ s ht] at h
    exact h.trans (mul_le_of_le_one_left (hM.nonneg t) ha)

private noncomputable def modular (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  ∑ k, M (|x k| / a)

private theorem modular_shrink {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {n : ℕ} (x : Fin n → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    modular M x b ≤ (a / b) * modular M x a := by
  have hb := ha.trans_le hab
  unfold modular
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have he : a / b * (|x k| / a) = |x k| / b := by
    calc
      _ = (|x k| / a * a) / b := by ring
      _ = _ := by rw [div_mul_cancel₀ _ ha.ne']
  rw [← he]
  exact orlicz_scale hM (div_nonneg ha.le hb.le) ((div_le_one hb).2 hab)

private noncomputable def radii (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {a | 0 < a ∧ modular M x a ≤ 1}

private theorem radii_nonempty {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {n : ℕ} (x : Fin n → ℝ) : (radii M x).Nonempty := by
  let b := max 1 (modular M x 1)
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : 0 < b := zero_lt_one.trans_le hb
  refine ⟨b, hb', (modular_shrink hM x zero_lt_one hb).trans ?_⟩
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_one hb').2 (le_max_right _ _)

private theorem radii_bdd (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    BddBelow (radii M x) :=
  ⟨0, fun _ h => h.1.le⟩

private theorem lux_nonneg {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {n : ℕ} (x : Fin n → ℝ) : 0 ≤ luxemburgNorm M x :=
  le_csInf (radii_nonempty hM x) (fun _ h => h.1.le)

private theorem lux_le {M : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha : 0 < a) (h : modular M x a ≤ 1) : luxemburgNorm M x ≤ a :=
  csInf_le (radii_bdd M x) (show a ∈ radii M x from ⟨ha, h⟩)

private theorem modular_le_of_lux_lt {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {n : ℕ} {x : Fin n → ℝ} {b : ℝ} (h : luxemburgNorm M x < b) :
    modular M x b ≤ 1 := by
  obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt (s := radii M x) (radii_nonempty hM x) h
  have hb : 0 < b := ha.1.trans hab
  calc
    modular M x b ≤ (a / b) * modular M x a := modular_shrink hM x ha.1 hab.le
    _ ≤ (a / b) * 1 := mul_le_mul_of_nonneg_left ha.2 (div_nonneg ha.1.le hb.le)
    _ ≤ 1 := by rw [mul_one]; exact (div_le_one hb).2 hab.le

private theorem le_lux {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {n : ℕ} {x : Fin n → ℝ} {b : ℝ} (hb : 0 < b) (h : 1 ≤ modular M x b) :
    b ≤ luxemburgNorm M x := by
  apply le_csInf (radii_nonempty hM x)
  intro a ha
  by_contra! hab
  have hlt : a / b < 1 := (div_lt_one hb).2 hab
  have hbound := (modular_shrink hM x ha.1 hab.le).trans
    (mul_le_mul_of_nonneg_left ha.2 (div_nonneg ha.1.le hb.le))
  rw [mul_one] at hbound
  exact (not_lt_of_ge h) (hbound.trans_lt hlt)

private theorem lux_eq_zero {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, x k = 0) : luxemburgNorm M x = 0 := by
  apply le_antisymm _ (lux_nonneg hM x)
  by_contra! h
  have hb : 0 < luxemburgNorm M x / 2 := by linarith
  have hmod : modular M x (luxemburgNorm M x / 2) ≤ 1 := by
    simp only [modular, hx, abs_zero, zero_div, hM.zero, Finset.sum_const_zero, zero_le_one]
  have := lux_le hb hmod
  linarith

private theorem coordinate_le {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {B : ℝ} (hB : 0 < B) (hMB : 1 ≤ M B) {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    |x k| ≤ B * luxemburgNorm M x := by
  by_cases hk : |x k| = 0
  · rw [hk]
    exact mul_nonneg hB.le (lux_nonneg hM x)
  · have hk' : 0 < |x k| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hk)
    have he : |x k| / (|x k| / B) = B := by
      apply (div_eq_iff (div_ne_zero hk hB.ne')).2
      rw [mul_comm B, div_mul_cancel₀ _ hB.ne']
    have hmod : 1 ≤ modular M x (|x k| / B) := by
      unfold modular
      calc
        1 ≤ M B := hMB
        _ = M (|x k| / (|x k| / B)) := congrArg M he.symm
        _ ≤ _ := Finset.single_le_sum (fun i _ => hM.nonneg (|x i| / (|x k| / B)))
          (Finset.mem_univ k)
    have h := le_lux hM (div_pos hk' hB) hmod
    simpa only [mul_comm B] using (div_le_iff₀ hB).1 h

private theorem root_power {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (a ^ (1 / r)) ^ r = a := by
  rw [one_div, Real.rpow_inv_rpow ha hr.ne']

private theorem power_root {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (a ^ r) ^ (1 / r) = a := by
  rw [one_div, Real.rpow_rpow_inv ha hr.ne']

private noncomputable def aggregate {m n : ℕ} (r : ℝ) (x : Fin m → Fin n → ℝ)
    (k : Fin n) : ℝ :=
  (∑ i, |x i k| ^ r) ^ (1 / r)

private noncomputable def flatNorm (M : ℝ → ℝ) (n : ℕ) : ℝ :=
  luxemburgNorm M (fun _ : Fin n => 1)

private theorem flat_bounds {M : ℝ → ℝ} (hM : IsOrliczFunction M) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (hl : 1 ≤ (n : ℝ) * M t) (hu : (n : ℝ) * M t ≤ 3) :
    1 / t ≤ flatNorm M n ∧ flatNorm M n ≤ 3 / t := by
  let x : Fin n → ℝ := fun _ => 1
  have he : modular M x (1 / t) = (n : ℝ) * M t := by
    simp only [modular, x, abs_one, one_div, inv_inv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have ha : 0 < 1 / t := one_div_pos.mpr ht
  have hab : 1 / t ≤ 3 / t := div_le_div_of_nonneg_right (by norm_num) ht.le
  refine ⟨le_lux hM ha (by rw [he]; exact hl), lux_le (ha.trans_le hab) ?_⟩
  have h := modular_shrink hM x ha hab
  rw [he] at h
  have hc : (1 / t) / (3 / t) = (1 : ℝ) / 3 := by
    field_simp [ht.ne'] <;> ring
  rw [hc] at h
  linarith

private noncomputable def blocks (m n : ℕ) (i : Fin m) (k : Fin (m * n)) : ℝ :=
  if i = (finProdFinEquiv.symm k : Fin m × Fin n).1 then 1 else 0

private theorem block_lux {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {m n : ℕ} (i : Fin m) : luxemburgNorm M (blocks m n i) = flatNorm M n := by
  change sInf (radii M (blocks m n i)) = sInf (radii M (fun _ : Fin n => 1))
  apply congrArg sInf
  apply Set.ext
  intro a
  have he : modular M (blocks m n i) a = modular M (fun _ : Fin n => 1) a := by
    unfold modular
    rw [← (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).sum_comp, Fintype.sum_prod_type]
    have hf (j : Fin m) (k : Fin n) :
        M (|blocks m n i (finProdFinEquiv (j, k))| / a) =
          if i = j then M (1 / a) else 0 := by
      by_cases hij : i = j <;> simp [blocks, hij, hM.zero]
    simp only [hf, abs_one]
    have hsum (j : Fin m) :
        (∑ _ : Fin n, if i = j then M (1 / a) else 0) =
          if i = j then (∑ _ : Fin n, M (1 / a)) else 0 := by
      by_cases hij : i = j <;> simp [hij]
    simp only [hsum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change (0 < a ∧ modular M (blocks m n i) a ≤ 1) ↔
    (0 < a ∧ modular M (fun _ : Fin n => 1) a ≤ 1)
  rw [he]

private theorem block_aggregate {m n : ℕ} {r : ℝ} (hr : 0 < r) :
    aggregate r (blocks m n) = (fun _ => 1) := by
  funext k
  let i₀ := (finProdFinEquiv.symm k : Fin m × Fin n).1
  have he (i : Fin m) : |blocks m n i k| ^ r = if i = i₀ then (1 : ℝ) else 0 := by
    change |if i = i₀ then (1 : ℝ) else 0| ^ r = _
    by_cases hi : i = i₀ <;> simp [hi, Real.zero_rpow hr.ne']
  simp only [aggregate, he, Finset.sum_ite_eq', Finset.mem_univ, if_true, Real.one_rpow]

private theorem block_tests {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 0 < p)
    {Cp Cq : ℝ}
    (hpconv : ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ),
      luxemburgNorm M (aggregate p x) ≤
        Cp * (∑ j, (luxemburgNorm M (x j)) ^ p) ^ (1 / p))
    (hqconc : ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ),
      (∑ j, (luxemburgNorm M (x j)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        Cq * luxemburgNorm M (aggregate 2 x))
    (m n : ℕ) :
    flatNorm M (m * n) ≤ Cp * ((m : ℝ) ^ (1 / p) * flatNorm M n) ∧
    (m : ℝ) ^ (1 / (2 : ℝ)) * flatNorm M n ≤ Cq * flatNorm M (m * n) := by
  have hf : 0 ≤ flatNorm M n := lux_nonneg hM _
  have he (r : ℝ) (hr : 0 < r) :
      (∑ i : Fin m, (luxemburgNorm M (blocks m n i)) ^ r) ^ (1 / r) =
        (m : ℝ) ^ (1 / r) * flatNorm M n := by
    simp only [block_lux hM, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Real.rpow_nonneg hf _), power_root hf hr]
  constructor
  · have h := hpconv m (m * n) (blocks m n)
    rw [block_aggregate hp, he p hp] at h
    exact h
  · have h := hqconc m (m * n) (blocks m n)
    rw [block_aggregate (by norm_num : 0 < (2 : ℝ)), he 2 (by norm_num)] at h
    exact h

private theorem block_sizes {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ m n : ℕ, 1 ≤ (n : ℝ) * b ∧ (n : ℝ) * b ≤ 3 ∧
      1 ≤ (m : ℝ) * n * a ∧ (m : ℝ) * n * a ≤ 3 ∧
      b ≤ 2 * ((m : ℝ) * a) ∧ (m : ℝ) * a ≤ 2 * b := by
  have hb' := ha.trans_le hab
  let n := ⌈1 / b⌉₊
  have hn₁ : 1 ≤ (n : ℝ) * b := (div_le_iff₀ hb').1 (Nat.le_ceil _)
  have hn₂ : (n : ℝ) * b ≤ 2 := by
    have hh := (Nat.ceil_lt_add_one (div_nonneg zero_le_one hb'.le) :
      (n : ℝ) < 1 / b + 1)
    have hmul := mul_lt_mul_of_pos_right hh hb'
    rw [add_mul, div_mul_cancel₀ 1 hb'.ne', one_mul] at hmul
    linarith
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr hb'))
  have hna : 0 < (n : ℝ) * a := mul_pos hn ha
  let m := ⌈1 / ((n : ℝ) * a)⌉₊
  have hm₁ : 1 ≤ (m : ℝ) * n * a := by
    rw [mul_assoc]
    exact (div_le_iff₀ hna).1 (Nat.le_ceil _)
  have hm₂ : (m : ℝ) * n * a ≤ 1 + (n : ℝ) * a := by
    have h := (Nat.ceil_lt_add_one (div_nonneg zero_le_one hna.le) :
      (m : ℝ) < 1 / ((n : ℝ) * a) + 1)
    have hh := mul_lt_mul_of_pos_right h hna
    rw [add_mul, div_mul_cancel₀ 1 hna.ne', one_mul, ← mul_assoc] at hh
    exact hh.le
  have hna_le : (n : ℝ) * a ≤ (n : ℝ) * b := mul_le_mul_of_nonneg_left hab hn.le
  refine ⟨m, n, hn₁, hn₂.trans (by norm_num), hm₁, by linarith, ?_, ?_⟩
  · calc
      b = 1 * b := (one_mul _).symm
      _ ≤ ((m : ℝ) * n * a) * b := mul_le_mul_of_nonneg_right hm₁ hb'.le
      _ = ((m : ℝ) * a) * ((n : ℝ) * b) := by ring
      _ ≤ ((m : ℝ) * a) * 2 :=
        mul_le_mul_of_nonneg_left hn₂ (mul_nonneg (Nat.cast_nonneg m) ha.le)
      _ = 2 * ((m : ℝ) * a) := mul_comm _ _
  · have hd : 1 / (n : ℝ) ≤ b := (div_le_iff₀ hn).2 (by rwa [mul_comm])
    have hma : (m : ℝ) * a ≤ 1 / (n : ℝ) + a := by
      apply (mul_le_mul_iff_left₀ hn).1
      rw [add_mul, div_mul_cancel₀ 1 hn.ne']
      simpa only [mul_right_comm (m : ℝ), mul_comm a (n : ℝ)] using hm₂
    linarith

private theorem forward_ratios {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {p : ℝ} (hp : 0 < p) (hpc : IsPConvex M p) (hqc : IsQConcave M 2) :
    ∃ K L : ℝ, 1 ≤ K ∧ 1 ≤ L ∧
      ∀ {s t : ℝ}, 0 < s → s ≤ t → M t ≤ 1 →
        M s / s ^ p ≤ K * (M t / t ^ p) ∧
        M t / t ^ (2 : ℝ) ≤ L * (M s / s ^ (2 : ℝ)) := by
  obtain ⟨Cp, hCp, hpc⟩ := hpc
  obtain ⟨Cq, hCq, hqc⟩ := hqc
  let P := (3 * Cp) ^ p
  let Q := (3 * Cq) ^ (2 : ℝ)
  have h3p : 0 ≤ 3 * Cp := mul_nonneg (by norm_num) hCp.le
  have h3q : 0 ≤ 3 * Cq := mul_nonneg (by norm_num) hCq.le
  have hP : 0 ≤ P := Real.rpow_nonneg h3p _
  have hQ : 0 ≤ Q := Real.rpow_nonneg h3q _
  refine ⟨max 1 (2 * P), max 1 (2 * Q), le_max_left _ _, le_max_left _ _, ?_⟩
  intro s t hs hst ht₁
  have ht := hs.trans_le hst
  have hMs := hM.pos s hs
  have hMt := hM.pos t ht
  obtain ⟨m, n, hn₁, hn₂, hmn₁, hmn₂, hml, hmu⟩ :=
    block_sizes hMs (orlicz_mono hM hs.le hst) ht₁
  obtain ⟨hnt, htn⟩ := flat_bounds hM n ht hn₁ hn₂
  obtain ⟨hms, hsm⟩ := flat_bounds hM (m * n) hs
    (by simpa only [Nat.cast_mul] using hmn₁) (by simpa only [Nat.cast_mul] using hmn₂)
  obtain ⟨hpblock, hqblock⟩ := block_tests hM hp hpc hqc m n
  have hmP := Real.rpow_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (1 / p)
  have hmQ := Real.rpow_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (1 / (2 : ℝ))
  have hple : t / s ≤ (3 * Cp) * (m : ℝ) ^ (1 / p) := by
    have h := hms.trans (hpblock.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htn hmP) hCp.le))
    have he : Cp * ((m : ℝ) ^ (1 / p) * (3 / t)) =
        ((3 * Cp) * (m : ℝ) ^ (1 / p)) / t := by ring
    rw [he] at h
    have hh := (le_div_iff₀ ht).1 h
    calc
      t / s = (1 / s) * t := by ring
      _ ≤ _ := hh
  have hqle : (m : ℝ) ^ (1 / (2 : ℝ)) ≤ (3 * Cq) * (t / s) := by
    have h := (mul_le_mul_of_nonneg_left hnt hmQ).trans
      (hqblock.trans (mul_le_mul_of_nonneg_left hsm hCq.le))
    have he : (m : ℝ) ^ (1 / (2 : ℝ)) * (1 / t) =
        (m : ℝ) ^ (1 / (2 : ℝ)) / t := by ring
    rw [he] at h
    refine ((div_le_iff₀ ht).1 h).trans_eq ?_
    ring
  have hp' := Real.rpow_le_rpow (div_nonneg ht.le hs.le) hple hp.le
  rw [Real.div_rpow ht.le hs.le, Real.mul_rpow h3p hmP,
    root_power (Nat.cast_nonneg m) hp] at hp'
  have hq' := Real.rpow_le_rpow hmQ hqle (by norm_num : (0 : ℝ) ≤ 2)
  rw [root_power (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) < 2),
    Real.mul_rpow h3q (div_nonneg ht.le hs.le),
    Real.div_rpow ht.le hs.le] at hq'
  have hsp := Real.rpow_pos_of_pos hs p
  have htp := Real.rpow_pos_of_pos ht p
  have hsq := Real.rpow_pos_of_pos hs (2 : ℝ)
  have htq := Real.rpow_pos_of_pos ht (2 : ℝ)
  change t ^ p / s ^ p ≤ P * (m : ℝ) at hp'
  change (m : ℝ) ≤ Q * (t ^ (2 : ℝ) / s ^ (2 : ℝ)) at hq'
  constructor
  · have hh := (div_le_iff₀ hsp).1 hp'
    have hprod : M s * t ^ p ≤ (2 * P * M t) * s ^ p := calc
      M s * t ^ p ≤ M s * (P * (m : ℝ) * s ^ p) := mul_le_mul_of_nonneg_left hh hMs.le
      _ = (P * ((m : ℝ) * M s)) * s ^ p := by ring
      _ ≤ (P * (2 * M t)) * s ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hP) hsp.le
      _ = (2 * P * M t) * s ^ p := by ring
    have hh' := (div_le_div_iff₀ hsp htp).2 hprod
    rw [mul_div_assoc] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_nonneg hMt.le htp.le))
  · have hh : (m : ℝ) * s ^ (2 : ℝ) ≤ Q * t ^ (2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hq' hsq.le
      rw [mul_assoc, div_mul_cancel₀ _ hsq.ne'] at h
      exact h
    have hprod : M t * s ^ (2 : ℝ) ≤ (2 * Q * M s) * t ^ (2 : ℝ) := calc
      M t * s ^ (2 : ℝ) ≤ (2 * ((m : ℝ) * M s)) * s ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right hml hsq.le
      _ = (2 * M s) * ((m : ℝ) * s ^ (2 : ℝ)) := by ring
      _ ≤ (2 * M s) * (Q * t ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) hMs.le)
      _ = (2 * Q * M s) * t ^ (2 : ℝ) := by ring
    have hh' := (div_le_div_iff₀ htq hsq).2 hprod
    rw [mul_div_assoc] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_nonneg hMs.le hsq.le))

private theorem small_orlicz {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    ∃ b : ℝ, 0 < b ∧ M b ≤ 1 := by
  let b := 1 / (M 1 + 1)
  have hd : 0 < M 1 + 1 := by linarith [hM.nonneg 1]
  have hb : 0 < b := one_div_pos.mpr hd
  have hb' : b ≤ 1 := (div_le_one hd).2 (by linarith [hM.nonneg 1])
  refine ⟨b, hb, ?_⟩
  have h := orlicz_scale hM hb.le hb' (t := (1 : ℝ))
  rw [mul_one] at h
  refine h.trans ?_
  change (1 / (M 1 + 1)) * M 1 ≤ 1
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_one hd).2 (by linarith)

private theorem equiv_lower {A f g : ℝ} (hA : 0 < A) (h : g ≤ A * f) :
    A⁻¹ * g ≤ f := by
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hA).2 (by simpa only [mul_comm] using h)

private theorem convex_model {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {p b K L : ℝ} (hp : 1 ≤ p) (hb : 0 < b) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hRatio : ∀ {a t : ℝ}, 0 < a → a ≤ t → t ≤ b →
      M a / a ^ p ≤ K * (M t / t ^ p) ∧
      M t / t ^ (2 : ℝ) ≤ L * (M a / a ^ (2 : ℝ))) :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧
      (∀ u, 0 ≤ u → 0 ≤ φ u) ∧ EquivNearZero (fun u => M (u ^ (1 / p))) φ := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hK' : 0 ≤ K := zero_le_one.trans hK
  let line (a u : ℝ) := (M a / a ^ p) * (u - a ^ p)
  let S (u : ℝ) := insert 0 ((fun a => line a u) '' Ioc 0 b)
  let φ (u : ℝ) := sSup (S u)
  have hz (u : ℝ) : 0 ∈ S u := Set.mem_insert _ _
  have hne (u : ℝ) : (S u).Nonempty := ⟨0, hz u⟩
  have hbound (u : ℝ) (hu : 0 ≤ u) : BddAbove (S u) := by
    refine ⟨K * (M b / b ^ p) * u, ?_⟩
    intro v hv
    rcases (Set.mem_insert_iff.mp hv) with rfl | ⟨a, ha, rfl⟩
    · exact mul_nonneg (mul_nonneg hK' (div_nonneg (hM.nonneg b) (Real.rpow_nonneg hb.le _))) hu
    · have ha' : 0 < a := ha.1
      have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha'.le _
      have hslope : 0 ≤ M a / a ^ p := div_nonneg (hM.nonneg _) hap
      exact (mul_le_mul_of_nonneg_left (sub_le_self u hap) hslope).trans
        (mul_le_mul_of_nonneg_right (hRatio ha' ha.2 le_rfl).1 hu)
  have hnon (u : ℝ) (hu : 0 ≤ u) : 0 ≤ φ u := le_csSup (hbound u hu) (hz u)
  have hline (a u : ℝ) (ha : a ∈ Ioc 0 b) (hu : 0 ≤ u) : line a u ≤ φ u :=
    le_csSup (hbound u hu) (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
  have hzero : φ 0 = 0 := by
    refine le_antisymm (csSup_le (hne 0) ?_) (hnon 0 le_rfl)
    intro v hv
    rcases (Set.mem_insert_iff.mp hv) with rfl | ⟨a, ha, rfl⟩
    · exact le_rfl
    · have hap := Real.rpow_nonneg (le_of_lt ha.1) p
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hM.nonneg _) hap) (sub_nonpos.mpr hap)
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) φ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy c d hc hd hcd
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change φ (c * x + d * y) ≤ c * φ x + d * φ y
    refine csSup_le (hne _) ?_
    intro v hv
    rcases (Set.mem_insert_iff.mp hv) with rfl | ⟨a, ha, rfl⟩
    · exact add_nonneg (mul_nonneg hc (hnon x hx)) (mul_nonneg hd (hnon y hy))
    · have he : line a (c * x + d * y) = c * line a x + d * line a y := by
        dsimp only [line]
        calc
          _ = (M a / a ^ p) * (c * x + d * y - (c + d) * a ^ p) := by
            rw [hcd, one_mul]
          _ = _ := by ring
      change line a (c * x + d * y) ≤ c * φ x + d * φ y
      rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_left (hline a x ha hx) hc)
        (mul_le_mul_of_nonneg_left (hline a y ha hy) hd)
  let A := max K (4 * L)
  have hA : 1 ≤ A := hK.trans (le_max_left _ _)
  refine ⟨φ, hconv, hzero, hnon, A, b ^ p, hA, Real.rpow_pos_of_pos hb _, ?_⟩
  intro u hu
  let t := u ^ (1 / p)
  have ht' : 0 ≤ t := Real.rpow_nonneg hu.1 _
  have htp : t ^ p = u := root_power hu.1 hp'
  have htb : t ≤ b := (Real.rpow_le_rpow_iff ht' hb.le hp').1 (by rw [htp]; exact hu.2)
  by_cases huu : u = 0
  · simp only [huu, hzero, Real.zero_rpow (one_div_pos.mpr hp').ne', hM.zero, mul_zero, le_rfl, and_self]
  · have ht : 0 < t := Real.rpow_pos_of_pos (lt_of_le_of_ne hu.1 (Ne.symm huu)) _
    have hupper : φ u ≤ K * M t := by
      refine csSup_le (hne _) ?_
      intro v hv
      rcases (Set.mem_insert_iff.mp hv) with rfl | ⟨a, ha, rfl⟩
      · exact mul_nonneg hK' (hM.nonneg _)
      · have ha' : 0 < a := ha.1
        have hap := Real.rpow_nonneg ha'.le p
        have hslope := div_nonneg (hM.nonneg a) hap
        by_cases hat : a ≤ t
        · calc
            line a u ≤ (M a / a ^ p) * u :=
              mul_le_mul_of_nonneg_left (sub_le_self u hap) hslope
            _ ≤ (K * (M t / t ^ p)) * u :=
              mul_le_mul_of_nonneg_right (hRatio ha' hat htb).1 hu.1
            _ = K * M t := by rw [← htp, mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht p).ne']
        · have hpow : u ≤ a ^ p :=
            htp.symm.trans_le (Real.rpow_le_rpow ht' (le_of_lt (lt_of_not_ge hat)) hp'.le)
          exact (mul_nonpos_of_nonneg_of_nonpos hslope (sub_nonpos.mpr hpow)).trans
            (mul_nonneg hK' (hM.nonneg _))
    have ha : 0 < t / 2 := div_pos ht (by norm_num)
    have hat : t / 2 ≤ t := by linarith
    have hap := Real.rpow_pos_of_pos ha p
    have hpow : 2 * (t / 2) ^ p ≤ u := by
      have hp₂ : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
      calc
        2 * (t / 2) ^ p ≤ (2 : ℝ) ^ p * (t / 2) ^ p := mul_le_mul_of_nonneg_right hp₂ hap.le
        _ = u := by rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le,
                          show 2 * (t / 2) = t by ring, htp]
    have hlower : M (t / 2) ≤ φ u := by
      refine le_trans ?_ (hline (t / 2) u ⟨ha, hat.trans htb⟩ hu.1)
      change M (t / 2) ≤ (M (t / 2) / (t / 2) ^ p) * (u - (t / 2) ^ p)
      calc
        M (t / 2) = (M (t / 2) / (t / 2) ^ p) * (t / 2) ^ p := (div_mul_cancel₀ _ hap.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hM.nonneg _) hap.le)
    have hdouble : M t ≤ (4 * L) * M (t / 2) := by
      have hh := (div_le_iff₀ (Real.rpow_pos_of_pos ht (2 : ℝ))).1 (hRatio ha hat htb).2
      rw [show t ^ (2 : ℝ) = 4 * (t / 2) ^ (2 : ℝ) by simp only [Real.rpow_two]; ring] at hh
      calc
        M t ≤ (L * (M (t / 2) / (t / 2) ^ (2 : ℝ))) * (4 * (t / 2) ^ (2 : ℝ)) := hh
        _ = (4 * L) * ((M (t / 2) / (t / 2) ^ (2 : ℝ)) * (t / 2) ^ (2 : ℝ)) := by ring
        _ = (4 * L) * M (t / 2) := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha (2 : ℝ)).ne']
    refine ⟨equiv_lower (zero_lt_one.trans_le hA) (hupper.trans ?_), ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg _)
    · exact hdouble.trans ((mul_le_mul_of_nonneg_left hlower (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnon u hu.1)))

private theorem concave_model {M : ℝ → ℝ} (hM : IsOrliczFunction M) {b L : ℝ}
    (hb : 0 < b) (hL : 1 ≤ L)
    (hRatio : ∀ {a t : ℝ}, 0 < a → a ≤ t → t ≤ b →
      M t / t ^ (2 : ℝ) ≤ L * (M a / a ^ (2 : ℝ))) :
    ∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧
      (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧ EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ := by
  let line (a u : ℝ) := M a + (M a / a ^ (2 : ℝ)) * u
  let S (u : ℝ) := (fun a => line a u) '' Ioc 0 b
  let ψ (u : ℝ) := sInf (S u)
  have hbmem : b ∈ Ioc (0 : ℝ) b := ⟨hb, le_rfl⟩
  have hne (u : ℝ) : (S u).Nonempty := ⟨line b u, b, hbmem, rfl⟩
  have hnonline (a u : ℝ) (ha : a ∈ Ioc 0 b) (hu : 0 ≤ u) : 0 ≤ line a u := by
    exact add_nonneg (hM.nonneg a) (mul_nonneg
      (div_nonneg (hM.nonneg a) (Real.rpow_nonneg (le_of_lt ha.1) _)) hu)
  have hbound (u : ℝ) (hu : 0 ≤ u) : BddBelow (S u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hnonline a u ha hu
  have hnon (u : ℝ) (hu : 0 ≤ u) : 0 ≤ ψ u := by
    refine le_csInf (hne u) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hnonline a u ha hu
  have hline (a u : ℝ) (ha : a ∈ Ioc 0 b) (hu : 0 ≤ u) : ψ u ≤ line a u :=
    csInf_le (hbound u hu) ⟨a, ha, rfl⟩
  have hzero : ψ 0 = 0 := by
    refine le_antisymm ?_ (hnon 0 le_rfl)
    by_contra! h
    have hMb : 0 < M b := hM.pos b hb
    let c := min 1 (ψ 0 / (2 * M b))
    have hc : 0 < c := lt_min zero_lt_one (div_pos h (mul_pos (by norm_num) hMb))
    have hc' : c ≤ 1 := min_le_left _ _
    have hcb : c * b ≤ b := mul_le_of_le_one_left hb.le hc'
    have hh := hline (c * b) 0 ⟨mul_pos hc hb, hcb⟩ le_rfl
    change ψ 0 ≤ M (c * b) + (M (c * b) / (c * b) ^ (2 : ℝ)) * 0 at hh
    rw [mul_zero, add_zero] at hh
    have hle : c * M b ≤ ψ 0 / 2 := by
      have hmin := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (ψ 0 / (2 * M b))) hMb.le
      refine hmin.trans_eq ?_
      field_simp [hMb.ne'] <;> ring
    have := hh.trans ((orlicz_scale hM hc.le hc').trans hle)
    linarith
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy c d hc hd hcd
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change c * ψ x + d * ψ y ≤ ψ (c * x + d * y)
    refine le_csInf (hne _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have he : c * line a x + d * line a y = line a (c * x + d * y) := by
      dsimp only [line]
      calc
        _ = (c + d) * M a + (M a / a ^ (2 : ℝ)) * (c * x + d * y) := by ring
        _ = _ := by rw [hcd, one_mul]
    change c * ψ x + d * ψ y ≤ line a (c * x + d * y)
    rw [← he]
    exact add_le_add (mul_le_mul_of_nonneg_left (hline a x ha hx) hc)
      (mul_le_mul_of_nonneg_left (hline a y ha hy) hd)
  let A := max 2 L
  have hA : 1 ≤ A := hL.trans (le_max_right _ _)
  have hr : 0 < (2 : ℝ) := by norm_num
  refine ⟨ψ, hconc, hzero, hnon, A, b ^ (2 : ℝ), hA, Real.rpow_pos_of_pos hb _, ?_⟩
  intro u hu
  let t := u ^ (1 / (2 : ℝ))
  have ht' : 0 ≤ t := Real.rpow_nonneg hu.1 _
  have htp : t ^ (2 : ℝ) = u := root_power hu.1 hr
  have htb : t ≤ b := (Real.rpow_le_rpow_iff ht' hb.le hr).1 (by rw [htp]; exact hu.2)
  by_cases huu : u = 0
  · simp only [huu, hzero, Real.zero_rpow (one_div_pos.mpr hr).ne', hM.zero, mul_zero, le_rfl, and_self]
  · have ht : 0 < t := Real.rpow_pos_of_pos (lt_of_le_of_ne hu.1 (Ne.symm huu)) _
    have hupper : ψ u ≤ 2 * M t := by
      refine (hline t u ⟨ht, htb⟩ hu.1).trans_eq ?_
      dsimp only [line]
      rw [← htp, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht (2 : ℝ)).ne']
      ring
    have hAl : 0 < A := zero_lt_one.trans_le hA
    refine ⟨equiv_lower hAl (hupper.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg _))), ?_⟩
    have hlower : M t / A ≤ ψ u := by
      refine le_csInf (hne u) ?_
      rintro _ ⟨a, ha, rfl⟩
      change M t / A ≤ line a u
      have ha' : 0 < a := ha.1
      have hterm : 0 ≤ (M a / a ^ (2 : ℝ)) * u :=
        mul_nonneg (div_nonneg (hM.nonneg _) (Real.rpow_nonneg ha'.le _)) hu.1
      apply (div_le_iff₀ hAl).2
      by_cases hat : a ≤ t
      · have hr' := (div_le_iff₀ (Real.rpow_pos_of_pos ht (2 : ℝ))).1 (hRatio ha' hat htb)
        rw [htp, mul_assoc] at hr'
        exact hr'.trans (calc
          L * ((M a / a ^ (2 : ℝ)) * u) ≤ A * ((M a / a ^ (2 : ℝ)) * u) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hterm
          _ ≤ A * line a u := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (hM.nonneg a)) hAl.le
          _ = line a u * A := mul_comm _ _)
      · exact (orlicz_mono hM ht.le (le_of_lt (lt_of_not_ge hat))).trans (calc
          M a ≤ line a u := le_add_of_nonneg_right hterm
          _ ≤ line a u * A := le_mul_of_one_le_right (hnonline a u ha hu.1) hA)
    exact ((div_le_iff₀ hAl).1 hlower).trans_eq (mul_comm (ψ u) A)

private theorem convex_mono {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ici (0 : ℝ)) g)
    (hg₀ : g 0 = 0) (hgn : ∀ u, 0 ≤ u → 0 ≤ g u) : MonotoneOn g (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  by_cases hy₀ : y = 0
  · have hx₀ : x = 0 := by linarith
    rw [hx₀, hy₀]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy₀)
    have hw : x / y ≤ 1 := (div_le_one hy').2 hxy
    have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := by
      change (0 : ℝ) ≤ 0
      exact le_rfl
    have h := hg.2 (show y ∈ Ici (0 : ℝ) from hy) h0
      (div_nonneg hx hy) (sub_nonneg.mpr hw) (show x / y + (1 - x / y) = 1 by ring)
    simp only [smul_eq_mul, div_mul_cancel₀ x hy₀, mul_zero, add_zero, hg₀] at h
    exact h.trans (mul_le_of_le_one_left (hgn y hy) hw)

private theorem concave_mono {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (hgn : ∀ u, 0 ≤ u → 0 ≤ g u) : MonotoneOn g (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  by_contra! h
  have hd : 0 < g x + 1 := by linarith [hgn x hx]
  let a := (g x - g y) / (g x + 1)
  have ha : 0 < a := div_pos (sub_pos.mpr h) hd
  have ha' : a ≤ 1 := (div_le_one hd).2 (by linarith [hgn y hy])
  let z := x + (y - x) / a
  have hz : 0 ≤ z := add_nonneg hx (div_nonneg (sub_nonneg.mpr hxy) ha.le)
  have he : (1 - a) * x + a * z = y := by
    dsimp only [z]
    rw [mul_add, mul_comm a ((y - x) / a), div_mul_cancel₀ _ ha.ne']
    ring
  have hh := hg.2 (show x ∈ Ici (0 : ℝ) from hx) (show z ∈ Ici (0 : ℝ) from hz)
    (sub_nonneg.mpr ha') ha.le (show (1 - a) + a = 1 by ring)
  simp only [smul_eq_mul, he] at hh
  have haa : a * g x + a = g x - g y := by
    calc
      a * g x + a = a * (g x + 1) := by ring
      _ = _ := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_nonneg ha.le (hgn z hz)]

private theorem bounded_comparison {F g : ℝ → ℝ}
    (hF : MonotoneOn F (Ici 0)) (hg : MonotoneOn g (Ici 0))
    (hFp : ∀ u, 0 < u → 0 < F u) (hFn : ∀ u, 0 ≤ u → 0 ≤ F u)
    (hgn : ∀ u, 0 ≤ u → 0 ≤ g u) (he : EquivNearZero F g) (U : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u ∈ Icc 0 U, g u ≤ A * F u ∧ F u ≤ A * g u := by
  obtain ⟨D, u₀, hD, hu₀, hnear⟩ := he
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hFu := hFp u₀ hu₀
  have hgu : 0 < g u₀ := by
    have hh := (hnear u₀ ⟨hu₀.le, le_rfl⟩).2
    by_contra! h
    exact (not_lt_of_ge (hh.trans (mul_nonpos_of_nonneg_of_nonpos hD'.le h))) hFu
  let V := max U u₀
  let A := max D (max (g V / F u₀) (F V / g u₀))
  have hDA : D ≤ A := le_max_left _ _
  refine ⟨A, hD.trans hDA, ?_⟩
  intro u hu
  have hV : 0 ≤ V := hu₀.le.trans (le_max_right _ _)
  have huV : u ≤ V := hu.2.trans (le_max_left _ _)
  by_cases hh : u ≤ u₀
  · have hgF := (hnear u ⟨hu.1, hh⟩).1
    rw [← div_eq_inv_mul] at hgF
    have hgF' := (div_le_iff₀ hD').1 hgF
    rw [mul_comm (F u)] at hgF'
    exact ⟨hgF'.trans (mul_le_mul_of_nonneg_right hDA (hFn u hu.1)),
      (hnear u ⟨hu.1, hh⟩).2.trans (mul_le_mul_of_nonneg_right hDA (hgn u hu.1))⟩
  · have hle : u₀ ≤ u := (lt_of_not_ge hh).le
    have hA : 0 ≤ A := zero_le_one.trans (hD.trans hDA)
    constructor
    · have h := (div_le_iff₀ hFu).1
        (show g V / F u₀ ≤ A from (le_max_left _ _).trans (le_max_right _ _))
      exact (hg hu.1 hV huV).trans (h.trans
        (mul_le_mul_of_nonneg_left (hF hu₀.le hu.1 hle) hA))
    · have h := (div_le_iff₀ hgu).1
        (show F V / g u₀ ≤ A from (le_max_right _ _).trans (le_max_right _ _))
      exact (hF hu.1 hV huV).trans (h.trans
        (mul_le_mul_of_nonneg_left (hg hu₀.le hu.1 hle) hA))

private theorem jensen {ι : Type*} {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ici (0 : ℝ)) g)
    (s : Finset ι) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    g (∑ i ∈ s, w i * z i) ≤ ∑ i ∈ s, w i * g (z i) := by
  classical
  revert w
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hsum
    simp at hsum
  | @insert i s hi ih =>
    intro w hw hsum
    rw [Finset.sum_insert hi] at hsum
    let b := ∑ j ∈ s, w j
    have hb : 0 ≤ b := Finset.sum_nonneg (fun j _ => hw j)
    by_cases hb₀ : b = 0
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ s) => hw j)).1 hb₀
      have htail (f : ι → ℝ) : ∑ j ∈ s, w j * f j = 0 := by
        calc
          _ = ∑ _j ∈ s, (0 : ℝ) := Finset.sum_congr rfl (fun j hj => by rw [hzero j hj, zero_mul])
          _ = 0 := Finset.sum_const_zero
      have hi₁ : w i = 1 := by
        change w i + b = 1 at hsum
        rwa [hb₀, add_zero] at hsum
      simp only [Finset.sum_insert hi, htail, hi₁, one_mul, add_zero, le_rfl]
    · have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
      let v (j : ι) := w j / b
      have hv (j : ι) : 0 ≤ v j := div_nonneg (hw j) hb
      have hvs : ∑ j ∈ s, v j = 1 := by
        change (∑ j ∈ s, w j / b) = 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hb₀
      have hnorm (f : ι → ℝ) : b * (∑ j ∈ s, v j * f j) = ∑ j ∈ s, w j * f j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change b * (w j / b * f j) = w j * f j
        calc
          _ = (w j / b * b) * f j := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hb₀]
      have hzn : 0 ≤ ∑ j ∈ s, v j * z j := Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hz j))
      have hm := hg.2 (show z i ∈ Ici (0 : ℝ) from hz i)
        (show (∑ j ∈ s, v j * z j) ∈ Ici (0 : ℝ) from hzn) (hw i) hb hsum
      simp only [smul_eq_mul] at hm
      simp only [Finset.sum_insert hi]
      rw [← hnorm z, ← hnorm (fun j => g (z j))]
      exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih v hv hvs) hb))

private theorem jensen_concave {ι : Type*} {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (s : Finset ι) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * g (z i)) ≤ g (∑ i ∈ s, w i * z i) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun u => -g u) := by
    refine ⟨hg.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hg.2 hx hy ha hb hab
    simpa only [smul_eq_mul, mul_neg, ← neg_add] using neg_le_neg h
  have h := jensen hconv s z hz w hw hsum
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h

private theorem sum_weights {m : ℕ} {d : Fin m → ℝ} {R r : ℝ}
    (hR : 0 < R) (hr : R ^ r = ∑ i, d i ^ r) : ∑ i, d i ^ r / R ^ r = 1 := by
  have hR' := (Real.rpow_pos_of_pos hR r).ne'
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← hr, mul_inv_cancel₀ hR']

private theorem modular_mix {M g : ℝ → ℝ} {m n : ℕ} {r R A U : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hA : 1 ≤ A)
    (hcmp : ∀ u ∈ Icc 0 U, g u ≤ A * M (u ^ (1 / r)) ∧ M (u ^ (1 / r)) ≤ A * g u)
    (x : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hd₀ : ∀ i, d i = 0 → ∀ k, x i k = 0) (hRpow : R ^ r = ∑ i, d i ^ r)
    (hsize : ∀ i k, (|x i k| / d i) ^ r ≤ U) :
    (ConvexOn ℝ (Ici (0 : ℝ)) g →
      modular M (aggregate r x) R ≤ (A * A) * ∑ i, (d i ^ r / R ^ r) * modular M (x i) (d i)) ∧
    (ConcaveOn ℝ (Ici (0 : ℝ)) g →
      (∑ i, (d i ^ r / R ^ r) * modular M (x i) (d i)) ≤ (A * A) * modular M (aggregate r x) R) := by
  let w (i : Fin m) := d i ^ r / R ^ r
  let z (k : Fin n) (i : Fin m) := (|x i k| / d i) ^ r
  let u (k : Fin n) := ∑ i, w i * z k i
  let F (v : ℝ) := M (v ^ (1 / r))
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hw (i : Fin m) : 0 ≤ w i := div_nonneg (Real.rpow_nonneg (hd i) _) (Real.rpow_nonneg hR.le _)
  have hw₁ : ∑ i, w i = 1 := sum_weights hR hRpow
  have hbase (k : Fin n) (i : Fin m) : 0 ≤ |x i k| / d i := div_nonneg (abs_nonneg _) (hd i)
  have hz (k : Fin n) (i : Fin m) : 0 ≤ z k i := Real.rpow_nonneg (hbase k i) _
  have hu (k : Fin n) : u k ∈ Icc 0 U := by
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hz k i)), ?_⟩
    calc
      u k ≤ ∑ i, w i * U := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hsize i k) (hw i))
      _ = U := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hpow (k : Fin n) : u k = (|aggregate r x k| / R) ^ r := by
    have hsum : 0 ≤ ∑ i, |x i k| ^ r :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (x i k)) _)
    have hagg : |aggregate r x k| ^ r = ∑ i, |x i k| ^ r := by
      have hnon : 0 ≤ aggregate r x k := Real.rpow_nonneg hsum _
      rw [abs_of_nonneg hnon]
      exact root_power hsum hr
    rw [Real.div_rpow (abs_nonneg _) hR.le, hagg]
    calc
      u k = ∑ i, (|x i k| ^ r) / R ^ r := by
        apply Finset.sum_congr rfl
        intro i _
        change (d i ^ r / R ^ r) * (|x i k| / d i) ^ r = |x i k| ^ r / R ^ r
        by_cases hi : d i = 0
        · simp only [hi, hd₀ i hi k, abs_zero, zero_div, Real.zero_rpow hr.ne', zero_mul]
        · have hp : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hi)
          have hp' := (Real.rpow_pos_of_pos hp r).ne'
          rw [Real.div_rpow (abs_nonneg _) (hd i)]
          calc
            _ = (|x i k| ^ r / d i ^ r * d i ^ r) / R ^ r := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hp']
      _ = (∑ i, |x i k| ^ r) / R ^ r := by simp only [div_eq_mul_inv, Finset.sum_mul]
  have hFz (k : Fin n) (i : Fin m) : F (z k i) = M (|x i k| / d i) := by
    exact congrArg M (power_root (hbase k i) hr)
  have hFu (k : Fin n) : F (u k) = M (|aggregate r x k| / R) := by
    change M (u k ^ (1 / r)) = _
    rw [hpow k, power_root (div_nonneg (abs_nonneg _) hR.le) hr]
  have hrow (k : Fin n) :
      (∑ i, w i * g (z k i)) ≤ A * (∑ i, w i * F (z k i)) ∧
      (∑ i, w i * F (z k i)) ≤ A * (∑ i, w i * g (z k i)) := by
    constructor
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm A (w i)]
      exact mul_le_mul_of_nonneg_left (hcmp (z k i) ⟨hz k i, hsize i k⟩).1 (hw i)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm A (w i)]
      exact mul_le_mul_of_nonneg_left (hcmp (z k i) ⟨hz k i, hsize i k⟩).2 (hw i)
  have hcomm :
      (∑ k, ∑ i, w i * M (|x i k| / d i)) = ∑ i, w i * modular M (x i) (d i) := by
    unfold modular
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  constructor
  · intro hg
    have hpoint (k : Fin n) : M (|aggregate r x k| / R) ≤
        (A * A) * ∑ i, w i * M (|x i k| / d i) := by
      rw [← hFu k]
      simp only [← hFz k]
      calc
        F (u k) ≤ A * g (u k) := (hcmp _ (hu k)).2
        _ ≤ A * (∑ i, w i * g (z k i)) :=
          mul_le_mul_of_nonneg_left (jensen hg Finset.univ (z k) (hz k) w hw hw₁) ha
        _ ≤ A * (A * ∑ i, w i * F (z k i)) := mul_le_mul_of_nonneg_left (hrow k).1 ha
        _ = _ := (mul_assoc _ _ _).symm
    change (∑ k, M (|aggregate r x k| / R)) ≤ (A * A) * ∑ i, w i * modular M (x i) (d i)
    rw [← hcomm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hpoint k)
  · intro hg
    have hpoint (k : Fin n) : (∑ i, w i * M (|x i k| / d i)) ≤
        (A * A) * M (|aggregate r x k| / R) := by
      rw [← hFu k]
      simp only [← hFz k]
      calc
        (∑ i, w i * F (z k i)) ≤ A * (∑ i, w i * g (z k i)) := (hrow k).2
        _ ≤ A * g (u k) :=
          mul_le_mul_of_nonneg_left (jensen_concave hg Finset.univ (z k) (hz k) w hw hw₁) ha
        _ ≤ A * (A * F (u k)) := mul_le_mul_of_nonneg_left (hcmp _ (hu k)).1 ha
        _ = _ := (mul_assoc _ _ _).symm
    change (∑ i, w i * modular M (x i) (d i)) ≤ (A * A) * ∑ k, M (|aggregate r x k| / R)
    rw [← hcomm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hpoint k)

private theorem comparison_for_orlicz {M g : ℝ → ℝ} (hM : IsOrliczFunction M)
    {r : ℝ} (hr : 0 < r) (hg : MonotoneOn g (Ici 0)) (hgn : ∀ u, 0 ≤ u → 0 ≤ g u)
    (he : EquivNearZero (fun u => M (u ^ (1 / r))) g) (U : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u ∈ Icc 0 U, g u ≤ A * M (u ^ (1 / r)) ∧ M (u ^ (1 / r)) ≤ A * g u := by
  have hm : MonotoneOn (fun u : ℝ => M (u ^ (1 / r))) (Ici 0) := by
    intro a ha b _ hab
    exact orlicz_mono hM (Real.rpow_nonneg ha _) (Real.rpow_le_rpow ha hab (one_div_pos.mpr hr).le)
  exact bounded_comparison hm hg (fun _ hu => hM.pos _ (Real.rpow_pos_of_pos hu _))
    (fun _ _ => hM.nonneg _) hgn he U

private theorem norm_data {M : ℝ → ℝ} (hM : IsOrliczFunction M) {m n : ℕ} {B r c : ℝ}
    (hB : 0 < B) (hMB : 1 ≤ M B) (hr : 0 < r) (hc : 0 < c)
    (x : Fin m → Fin n → ℝ) :
    let S := ∑ i, (luxemburgNorm M (x i)) ^ r
    let d (i : Fin m) := c * luxemburgNorm M (x i)
    let R := c * S ^ (1 / r)
    0 ≤ S ∧ (∀ i, 0 ≤ d i) ∧ (∀ i, d i = 0 → ∀ k, x i k = 0) ∧
    R ^ r = (∑ i, d i ^ r) ∧
    (∀ i k, (|x i k| / d i) ^ r ≤ (B / c) ^ r) ∧
    (S = 0 → luxemburgNorm M (aggregate r x) = 0) := by
  dsimp only
  let S := ∑ i, (luxemburgNorm M (x i)) ^ r
  let d (i : Fin m) := c * luxemburgNorm M (x i)
  let R := c * S ^ (1 / r)
  change 0 ≤ S ∧ (∀ i, 0 ≤ d i) ∧ (∀ i, d i = 0 → ∀ k, x i k = 0) ∧
    R ^ r = (∑ i, d i ^ r) ∧
    (∀ i k, (|x i k| / d i) ^ r ≤ (B / c) ^ r) ∧
    (S = 0 → luxemburgNorm M (aggregate r x) = 0)
  have hrow (i : Fin m) : 0 ≤ luxemburgNorm M (x i) := lux_nonneg hM _
  have hpow (i : Fin m) : 0 ≤ (luxemburgNorm M (x i)) ^ r := Real.rpow_nonneg (hrow i) _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hpow i)
  have hd (i : Fin m) : 0 ≤ d i := mul_nonneg hc.le (hrow i)
  have hrow₀ (i : Fin m) (hi : luxemburgNorm M (x i) = 0) (k : Fin n) : x i k = 0 := by
    have h := coordinate_le hM hB hMB (x i) k
    rw [hi, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  refine ⟨hS, hd, fun i hi => hrow₀ i ((mul_eq_zero.mp hi).resolve_left hc.ne'), ?_, ?_, ?_⟩
  · change (c * S ^ (1 / r)) ^ r = ∑ i, (c * luxemburgNorm M (x i)) ^ r
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hS _), root_power hS hr]
    have hmul (i : Fin m) : (c * luxemburgNorm M (x i)) ^ r =
        c ^ r * (luxemburgNorm M (x i)) ^ r := Real.mul_rpow hc.le (hrow i)
    simp only [hmul, ← Finset.mul_sum, S]
  · intro i k
    apply Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (hd i)) _ hr.le
    by_cases hi : luxemburgNorm M (x i) = 0
    · rw [hrow₀ i hi k, abs_zero, zero_div]
      exact div_nonneg hB.le hc.le
    · have hi' := lt_of_le_of_ne (hrow i) (Ne.symm hi)
      apply (div_le_iff₀ (mul_pos hc hi')).2
      calc
        |x i k| ≤ B * luxemburgNorm M (x i) := coordinate_le hM hB hMB _ _
        _ = (B / c) * (c * luxemburgNorm M (x i)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  · intro hh
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hpow i)).1 hh
    have hzero (i : Fin m) : luxemburgNorm M (x i) = 0 := by
      have he := hz i (Finset.mem_univ i)
      by_contra hi
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hrow i) (Ne.symm hi)) r).ne' he
    apply lux_eq_zero hM
    intro k
    have hcoord (i : Fin m) : x i k = 0 := hrow₀ i (hzero i) k
    simp only [aggregate, hcoord, abs_zero,
      Real.zero_rpow hr.ne', Finset.sum_const_zero, Real.zero_rpow (one_div_pos.mpr hr).ne']

private theorem convex_to_p {M g : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 0 < p)
    (hg : ConvexOn ℝ (Ici (0 : ℝ)) g) (hg₀ : g 0 = 0) (hgn : ∀ u, 0 ≤ u → 0 ≤ g u)
    (he : EquivNearZero (fun u => M (u ^ (1 / p))) g) : IsPConvex M p := by
  obtain ⟨B, hB₁, hMB⟩ := Filter.exists_le_of_tendsto_atTop hM.tendsto_atTop 1 1
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  obtain ⟨A, hA, hcmp⟩ :=
    comparison_for_orlicz hM hp (convex_mono hg hg₀ hgn) hgn he ((B / 2) ^ p)
  have hAA : 1 ≤ A * A := hA.trans (le_mul_of_one_le_left (zero_le_one.trans hA) hA)
  have hAA' : 0 < A * A := zero_lt_one.trans_le hAA
  refine ⟨2 * (A * A), mul_pos (by norm_num) hAA', ?_⟩
  intro m n x
  let S := ∑ i, (luxemburgNorm M (x i)) ^ p
  let d (i : Fin m) := 2 * luxemburgNorm M (x i)
  let R := 2 * S ^ (1 / p)
  obtain ⟨hS, hd, hd₀, hRpow, hsize, hzero⟩ :=
    norm_data hM hB hMB hp (show (0 : ℝ) < 2 by norm_num) x
  change luxemburgNorm M (aggregate p x) ≤ (2 * (A * A)) * S ^ (1 / p)
  by_cases hS₀ : S = 0
  · simp only [hzero hS₀, hS₀, Real.zero_rpow (one_div_pos.mpr hp).ne', mul_zero, le_rfl]
  · have hS' : 0 < S := lt_of_le_of_ne hS (Ne.symm hS₀)
    have hR : 0 < R := mul_pos (by norm_num) (Real.rpow_pos_of_pos hS' _)
    have hrow (i : Fin m) : modular M (x i) (d i) ≤ 1 := by
      by_cases hi : luxemburgNorm M (x i) = 0
      · have hdi : d i = 0 := by dsimp only [d]; rw [hi, mul_zero]
        simp only [modular, hdi, div_zero, hM.zero, Finset.sum_const_zero, zero_le_one]
      · have hpos := lt_of_le_of_ne (lux_nonneg hM (x i)) (Ne.symm hi)
        apply modular_le_of_lux_lt hM
        change luxemburgNorm M (x i) < 2 * luxemburgNorm M (x i)
        linarith
    have hw₁ := sum_weights (d := d) (r := p) hR hRpow
    have hweighted : (∑ i, (d i ^ p / R ^ p) * modular M (x i) (d i)) ≤ 1 := by
      calc
        _ ≤ ∑ i, (d i ^ p / R ^ p) * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hrow i)
            (div_nonneg (Real.rpow_nonneg (hd i) _) (Real.rpow_nonneg hR.le _))
        _ = 1 := by simp only [mul_one, hw₁]
    have hmod := (modular_mix hp hR hA hcmp x d hd hd₀ hRpow hsize).1 hg
    have hmod' : modular M (aggregate p x) R ≤ A * A :=
      hmod.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hweighted hAA'.le)
    have hRT : R ≤ (A * A) * R := le_mul_of_one_le_left hR.le hAA
    have htest : modular M (aggregate p x) ((A * A) * R) ≤ 1 := by
      calc
        _ ≤ (R / ((A * A) * R)) * modular M (aggregate p x) R :=
          modular_shrink hM _ hR hRT
        _ ≤ (R / ((A * A) * R)) * (A * A) :=
          mul_le_mul_of_nonneg_left hmod' (div_nonneg hR.le (mul_nonneg hAA'.le hR.le))
        _ = 1 := by
          rw [mul_comm, ← mul_div_assoc, div_self (mul_pos hAA' hR).ne']
    calc
      _ ≤ (A * A) * R := lux_le (mul_pos hAA' hR) htest
      _ = _ := by dsimp only [R]; ring

private theorem concave_to_q {M g : ℝ → ℝ} (hM : IsOrliczFunction M)
    (hg : ConcaveOn ℝ (Ici (0 : ℝ)) g) (hgn : ∀ u, 0 ≤ u → 0 ≤ g u)
    (he : EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) g) : IsQConcave M 2 := by
  obtain ⟨B, hB₁, hMB⟩ := Filter.exists_le_of_tendsto_atTop hM.tendsto_atTop 1 1
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  have hq : 0 < (2 : ℝ) := by norm_num
  obtain ⟨A, hA, hcmp⟩ :=
    comparison_for_orlicz hM hq (concave_mono hg hgn) hgn he ((B / (1 / 2)) ^ (2 : ℝ))
  have hAA : 1 ≤ A * A := hA.trans (le_mul_of_one_le_left (zero_le_one.trans hA) hA)
  have hAA' : 0 < A * A := zero_lt_one.trans_le hAA
  refine ⟨2 * (A * A), mul_pos (by norm_num) hAA', ?_⟩
  intro m n x
  let S := ∑ i, (luxemburgNorm M (x i)) ^ (2 : ℝ)
  let d (i : Fin m) := (1 / 2) * luxemburgNorm M (x i)
  let R := (1 / 2) * S ^ (1 / (2 : ℝ))
  obtain ⟨hS, hd, hd₀, hRpow, hsize, _⟩ :=
    norm_data hM hB hMB hq (show (0 : ℝ) < 1 / 2 by norm_num) x
  change S ^ (1 / (2 : ℝ)) ≤ (2 * (A * A)) * luxemburgNorm M (aggregate 2 x)
  by_cases hS₀ : S = 0
  · rw [hS₀, Real.zero_rpow (one_div_pos.mpr hq).ne']
    exact mul_nonneg (mul_nonneg (by norm_num) hAA'.le) (lux_nonneg hM _)
  · have hS' : 0 < S := lt_of_le_of_ne hS (Ne.symm hS₀)
    have hR : 0 < R := mul_pos (by norm_num) (Real.rpow_pos_of_pos hS' _)
    have hw₁ := sum_weights (d := d) (r := 2) hR hRpow
    have hweighted : 1 ≤ ∑ i, (d i ^ (2 : ℝ) / R ^ (2 : ℝ)) * modular M (x i) (d i) := by
      calc
        1 = ∑ i, (d i ^ (2 : ℝ) / R ^ (2 : ℝ)) * 1 := by simp only [mul_one, hw₁]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : d i = 0
          · simp only [hi, Real.zero_rpow hq.ne', zero_div, zero_mul, le_rfl]
          · have hdi := lt_of_le_of_ne (hd i) (Ne.symm hi)
            have hlt : d i < luxemburgNorm M (x i) := by
              have : 0 < (1 / 2 : ℝ) * luxemburgNorm M (x i) := hdi
              change (1 / 2) * luxemburgNorm M (x i) < luxemburgNorm M (x i)
              linarith
            have hrow : 1 ≤ modular M (x i) (d i) := by
              by_contra! hh
              exact (not_le_of_gt hlt) (lux_le hdi hh.le)
            exact mul_le_mul_of_nonneg_left hrow
              (div_nonneg (Real.rpow_nonneg (hd i) _) (Real.rpow_nonneg hR.le _))
    have hmod := hweighted.trans ((modular_mix hq hR hA hcmp x d hd hd₀ hRpow hsize).2 hg)
    let T := R / (A * A)
    have hT : 0 < T := div_pos hR hAA'
    have hTR : T ≤ R := div_le_self hR.le hAA
    have htest : 1 ≤ modular M (aggregate 2 x) T := by
      have hrescale := modular_shrink hM (aggregate 2 x) hT hTR
      calc
        1 ≤ (A * A) * modular M (aggregate 2 x) R := hmod
        _ ≤ (A * A) * ((T / R) * modular M (aggregate 2 x) T) :=
          mul_le_mul_of_nonneg_left hrescale hAA'.le
        _ = modular M (aggregate 2 x) T := by
          have hh : (A * A) * (T / R) = 1 := by
            have hT' : (A * A) * T = R := by
              rw [mul_comm]
              exact div_mul_cancel₀ R hAA'.ne'
            rw [← mul_div_assoc, hT', div_self hR.ne']
          rw [← mul_assoc, hh, one_mul]
    have hlux : T ≤ luxemburgNorm M (aggregate 2 x) := le_lux hM hT htest
    have hh := (div_le_iff₀ hAA').1 hlux
    calc
      S ^ (1 / (2 : ℝ)) = 2 * R := by dsimp only [R]; ring
      _ ≤ 2 * (luxemburgNorm M (aggregate 2 x) * (A * A)) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring

theorem main_proof :
    ∀ (M : ℝ → ℝ) (p : ℝ),
      IsOrliczFunction M → 1 ≤ p →
      ((IsPConvex M p ∧ IsQConcave M 2) ↔
       ((∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ φ u) ∧
           EquivNearZero (fun u => M (u ^ (1 / p))) φ) ∧
        (∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧
           EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ))) := by
  intro M p hM hp
  have hp' : 0 < p := zero_lt_one.trans_le hp
  constructor
  · rintro ⟨hpc, hqc⟩
    obtain ⟨b, hb, hMb⟩ := small_orlicz hM
    obtain ⟨K, L, hK, hL, hrat⟩ := forward_ratios hM hp' hpc hqc
    have hlocal {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
        M a / a ^ p ≤ K * (M t / t ^ p) ∧
        M t / t ^ (2 : ℝ) ≤ L * (M a / a ^ (2 : ℝ)) :=
      hrat ha hat ((orlicz_mono hM (ha.le.trans hat) htb).trans hMb)
    exact ⟨convex_model hM hp hb hK hL hlocal,
      concave_model hM hb hL (fun {a t} ha hat htb => (hlocal (a := a) (t := t) ha hat htb).2)⟩
  · rintro ⟨⟨φ, hφ, hφ₀, hφn, hφe⟩, ⟨ψ, hψ, _, hψn, hψe⟩⟩
    exact ⟨convex_to_p hM hp' hφ hφ₀ hφn hφe, concave_to_q hM hψ hψn hψe⟩

end OrliczConcavificationProof

theorem OMA.solution : type_of% @OMA.S_mo_285706.main := OrliczConcavificationProof.main_proof
