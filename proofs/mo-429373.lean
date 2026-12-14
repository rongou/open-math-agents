import OMAStatements.S_mo_429373

namespace OMA.S_mo_429373

private def lorentzB (u w : Fin 3 → ℝ) : ℝ :=
  u 0 * w 0 - u 1 * w 1 - u 2 * w 2

private lemma lorentzQ_add_smul (u w : Fin 3 → ℝ) (t : ℝ) :
    lorentzQ (u + t • w) = lorentzQ u + 2 * lorentzB u w * t + lorentzQ w * t ^ 2 := by
  simp only [lorentzQ, lorentzB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma nonneg_of_quad_pos {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 < a + b * t + c * t ^ 2) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  set M : ℝ := |b| + |c| + 1
  have hM : 0 < M := by positivity
  set t : ℝ := min 1 (-a / (2 * M))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ -a / (2 * M) := min_le_right _ _
  have hbt : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) ht_pos.le
  have hct : c * t ^ 2 ≤ |c| * t := by
    have ht2 : t ^ 2 ≤ t := by nlinarith
    calc c * t ^ 2 ≤ |c| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg t)
      _ ≤ |c| * t := mul_le_mul_of_nonneg_left ht2 (abs_nonneg c)
  have hMt : (|b| + |c|) * t ≤ M * t := by nlinarith
  have hMt2 : M * t ≤ -a / 2 := by
    have := mul_le_mul_of_nonneg_left ht_le_div hM.le
    have hEq : M * (-a / (2 * M)) = -a / 2 := by field_simp [hM.ne']
    linarith
  have hpos := h t ht_pos
  linarith

private lemma lorentzQ_eq_zero_of_null (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (hg : ∀ v, g v ∈ lorentzCone ↔ v ∈ lorentzCone)
    {v : Fin 3 → ℝ} (hv0 : 0 < v 0) (hvQ : lorentzQ v = 0) :
    lorentzQ (g v) = 0 := by
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  have hpert : ∀ t : ℝ, 0 < t → g v + t • g e0 ∈ lorentzCone := by
    intro t ht
    have hmem : v + t • e0 ∈ lorentzCone := by
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Matrix.cons_val_zero]
        linarith
      · rw [lorentzQ_add_smul]
        have he0Q : lorentzQ e0 = 1 := by simp [lorentzQ, e0]
        have hB : lorentzB v e0 = v 0 := by simp [lorentzB, e0]
        rw [hvQ, he0Q, hB]
        nlinarith
    have hgv := (hg (v + t • e0)).mpr hmem
    simpa [map_add, map_smul] using hgv
  have hgv0_nonneg : 0 ≤ (g v) 0 := by
    apply nonneg_of_quad_pos (b := (g e0) 0) (c := 0)
    intro t ht
    have h1 := (hpert t ht).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith
  have hgvQ_nonneg : 0 ≤ lorentzQ (g v) := by
    apply nonneg_of_quad_pos (b := 2 * lorentzB (g v) (g e0)) (c := lorentzQ (g e0))
    intro t ht
    have h2 := (hpert t ht).2
    rwa [lorentzQ_add_smul] at h2
  by_contra hne
  have hpos : 0 < lorentzQ (g v) := lt_of_le_of_ne hgvQ_nonneg (Ne.symm hne)
  have hgv0_pos : 0 < (g v) 0 := by
    have hsq : 0 < ((g v) 0) ^ 2 := by
      simp only [lorentzQ] at hpos
      nlinarith [sq_nonneg ((g v) 1), sq_nonneg ((g v) 2)]
    have hne0 : (g v) 0 ≠ 0 := by
      intro hz; rw [hz] at hsq; norm_num at hsq
    exact lt_of_le_of_ne hgv0_nonneg (Ne.symm hne0)
  have hv_in : v ∈ lorentzCone := (hg v).mp ⟨hgv0_pos, hpos⟩
  linarith [hv_in.2]

private lemma lorentzQ_expand (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    lorentzQ (g v) =
      lorentzQ (g ![1, 0, 0]) * (v 0) ^ 2 +
      lorentzQ (g ![0, 1, 0]) * (v 1) ^ 2 +
      lorentzQ (g ![0, 0, 1]) * (v 2) ^ 2 +
      2 * lorentzB (g ![1, 0, 0]) (g ![0, 1, 0]) * v 0 * v 1 +
      2 * lorentzB (g ![1, 0, 0]) (g ![0, 0, 1]) * v 0 * v 2 +
      2 * lorentzB (g ![0, 1, 0]) (g ![0, 0, 1]) * v 1 * v 2 := by
  have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, lorentzQ, lorentzB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lorentzB_pos_of_cone {u w : Fin 3 → ℝ}
    (hu : u ∈ lorentzCone) (hw : w ∈ lorentzCone) : 0 < lorentzB u w := by
  rcases hu with ⟨hu0, huQ⟩
  rcases hw with ⟨hw0, hwQ⟩
  simp only [lorentzQ] at huQ hwQ
  simp only [lorentzB]
  have h1 : 0 < (u 0 * w 0) ^ 2 - (u 1 * w 1 + u 2 * w 2) ^ 2 := by
    nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 1), sq_nonneg (u 2),
      sq_nonneg (w 0)]
  have h2 : 0 < u 0 * w 0 := mul_pos hu0 hw0
  nlinarith

private lemma lorentzB_neg_of_neg {u w : Fin 3 → ℝ}
    (hu : u ∈ lorentzCone) (hw0 : w 0 < 0) (hwQ : 0 < lorentzQ w) :
    lorentzB u w < 0 := by
  have hneg : -w ∈ lorentzCone := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.neg_apply]; linarith
    · simp only [lorentzQ, Pi.neg_apply] at hwQ ⊢; linarith
  have hpos := lorentzB_pos_of_cone hu hneg
  simp only [lorentzB, Pi.neg_apply] at hpos ⊢
  linarith

end OMA.S_mo_429373

theorem OMA.solution : type_of% @OMA.S_mo_429373.main := by
  intro g
  constructor
  · intro hg
    have h1 := OMA.S_mo_429373.lorentzQ_eq_zero_of_null g hg (v := ![1, 1, 0])
      (by norm_num) (by simp [OMA.S_mo_429373.lorentzQ])
    have h2 := OMA.S_mo_429373.lorentzQ_eq_zero_of_null g hg (v := ![1, -1, 0])
      (by norm_num) (by simp [OMA.S_mo_429373.lorentzQ])
    have h3 := OMA.S_mo_429373.lorentzQ_eq_zero_of_null g hg (v := ![1, 0, 1])
      (by norm_num) (by simp [OMA.S_mo_429373.lorentzQ])
    have h4 := OMA.S_mo_429373.lorentzQ_eq_zero_of_null g hg (v := ![1, 0, -1])
      (by norm_num) (by simp [OMA.S_mo_429373.lorentzQ])
    have h5 := OMA.S_mo_429373.lorentzQ_eq_zero_of_null g hg (v := ![5, 3, 4])
      (by norm_num) (by simp [OMA.S_mo_429373.lorentzQ]; norm_num)
    rw [OMA.S_mo_429373.lorentzQ_expand] at h1 h2 h3 h4 h5
    simp at h1 h2 h3 h4 h5
    have he0 : ![1, 0, 0] ∈ OMA.S_mo_429373.lorentzCone := by
      refine ⟨by norm_num, ?_⟩
      simp [OMA.S_mo_429373.lorentzQ]
    have hge0 : g ![1, 0, 0] ∈ OMA.S_mo_429373.lorentzCone := (hg ![1, 0, 0]).mpr he0
    refine ⟨OMA.S_mo_429373.lorentzQ (g ![1, 0, 0]), hge0.2, ?_, hge0.1⟩
    intro v
    rw [OMA.S_mo_429373.lorentzQ_expand]
    have hq1 : OMA.S_mo_429373.lorentzQ (g ![0, 1, 0]) = -OMA.S_mo_429373.lorentzQ (g ![1, 0, 0]) := by
      linarith
    have hq2 : OMA.S_mo_429373.lorentzQ (g ![0, 0, 1]) = -OMA.S_mo_429373.lorentzQ (g ![1, 0, 0]) := by
      linarith
    have hb01 : OMA.S_mo_429373.lorentzB (g ![1, 0, 0]) (g ![0, 1, 0]) = 0 := by linarith
    have hb02 : OMA.S_mo_429373.lorentzB (g ![1, 0, 0]) (g ![0, 0, 1]) = 0 := by linarith
    have hb12 : OMA.S_mo_429373.lorentzB (g ![0, 1, 0]) (g ![0, 0, 1]) = 0 := by linarith
    rw [hq1, hq2, hb01, hb02, hb12]
    simp only [OMA.S_mo_429373.lorentzQ]
    ring
  · rintro ⟨c, hc, hQ, hge0_pos⟩ v
    have hB : ∀ u w, OMA.S_mo_429373.lorentzB (g u) (g w) = c * OMA.S_mo_429373.lorentzB u w := by
      intro u w
      have hsum := hQ (u + w)
      have hu := hQ u
      have hw := hQ w
      rw [map_add] at hsum
      have h1 : OMA.S_mo_429373.lorentzQ (g u + g w) =
          OMA.S_mo_429373.lorentzQ (g u) + 2 * OMA.S_mo_429373.lorentzB (g u) (g w) +
          OMA.S_mo_429373.lorentzQ (g w) := by
        simpa using OMA.S_mo_429373.lorentzQ_add_smul (g u) (g w) 1
      have h2 : OMA.S_mo_429373.lorentzQ (u + w) =
          OMA.S_mo_429373.lorentzQ u + 2 * OMA.S_mo_429373.lorentzB u w +
          OMA.S_mo_429373.lorentzQ w := by
        simpa using OMA.S_mo_429373.lorentzQ_add_smul u w 1
      rw [h1, h2, hu, hw] at hsum
      linarith
    have hge0_cone : g ![1, 0, 0] ∈ OMA.S_mo_429373.lorentzCone := by
      refine ⟨hge0_pos, ?_⟩
      rw [hQ]
      simp [OMA.S_mo_429373.lorentzQ, hc]
    constructor
    · intro hgv
      have hvQ : 0 < OMA.S_mo_429373.lorentzQ v := by
        have h1 := hgv.2
        rw [hQ] at h1
        nlinarith
      have hBpos : 0 < OMA.S_mo_429373.lorentzB (g ![1, 0, 0]) (g v) :=
        OMA.S_mo_429373.lorentzB_pos_of_cone hge0_cone hgv
      rw [hB] at hBpos
      have hBe0 : OMA.S_mo_429373.lorentzB ![1, 0, 0] v = v 0 := by
        simp [OMA.S_mo_429373.lorentzB]
      rw [hBe0] at hBpos
      exact ⟨by nlinarith, hvQ⟩
    · intro hv
      have hgvQ : 0 < OMA.S_mo_429373.lorentzQ (g v) := by
        rw [hQ]
        exact mul_pos hc hv.2
      have hBpos : 0 < OMA.S_mo_429373.lorentzB (g ![1, 0, 0]) (g v) := by
        rw [hB]
        have hBe0 : OMA.S_mo_429373.lorentzB ![1, 0, 0] v = v 0 := by
          simp [OMA.S_mo_429373.lorentzB]
        rw [hBe0]
        exact mul_pos hc hv.1
      have hgv0 : 0 < (g v) 0 := by
        by_contra hle
        push Not at hle
        have hlt : (g v) 0 < 0 := by
          have hne : (g v) 0 ≠ 0 := by
            intro hz
            simp only [OMA.S_mo_429373.lorentzQ, hz] at hgvQ
            nlinarith [sq_nonneg ((g v) 1), sq_nonneg ((g v) 2)]
          exact lt_of_le_of_ne hle hne
        have hBneg := OMA.S_mo_429373.lorentzB_neg_of_neg hge0_cone hlt hgvQ
        linarith
      exact ⟨hgv0, hgvQ⟩
