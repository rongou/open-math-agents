import OMAReductions.R_mo_144081_R2

/-!
# Three-point Gilbert–Pollak / Fermat–Torricelli inequality

We prove `OMA.R_mo_144081_R2.H1`: for points `a, b, c, x` in `EuclideanSpace ℝ (Fin 2)` with
`dist a c ≤ dist a b` and `dist b c ≤ dist a b`,
`(√3 / 2) * (dist a c + dist b c) ≤ dist x a + dist x b + dist x c`.

Translating `c` to the origin (`u = a - c`, `v = b - c`, `w = x - c`) and letting `R` be rotation
by `±60°` (choosing the sign matching the orientation of `(u, v)`), the triangle inequality yields
`‖u - R v‖ ≤ ‖w - u‖ + ‖w - v‖ + ‖w‖`. Using Lagrange's identity and the longest-side condition
`2 (u · v) ≤ ‖u‖ ‖v‖`, we obtain `‖u - R v‖² ≥ ‖u‖² + ‖v‖² + ‖u‖ ‖v‖ ≥ (3 / 4) (‖u‖ + ‖v‖)²`.

-- Credit: @bigdegenenergy
-/

namespace OMA.P_mo_144081_R2_H1

private lemma norm_sq_fin2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private noncomputable def rot60 (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(1 / 2 : ℝ) * z 0 - σ * (Real.sqrt 3 / 2) * z 1,
      σ * (Real.sqrt 3 / 2) * z 0 + (1 / 2 : ℝ) * z 1]

private lemma rot60_apply_zero (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rot60 σ z 0 = (1 / 2 : ℝ) * z 0 - σ * (Real.sqrt 3 / 2) * z 1 := by
  simp [rot60]

private lemma rot60_apply_one (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rot60 σ z 1 = σ * (Real.sqrt 3 / 2) * z 0 + (1 / 2 : ℝ) * z 1 := by
  simp [rot60]

private lemma rot60_sub (σ : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    rot60 σ z₁ - rot60 σ z₂ = rot60 σ (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [rot60_apply_zero, rot60_apply_one] <;> ring

private lemma norm_rot60 (σ : ℝ) (hσ : σ ^ 2 = 1) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖rot60 σ z‖ = ‖z‖ := by
  have hsq : ‖rot60 σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, rot60_apply_zero, rot60_apply_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination ((z 0) ^ 2 + (z 1) ^ 2) * (1 / 4 * (σ ^ 2 * h3 + 3 * hσ))
  nlinarith [norm_nonneg (rot60 σ z), norm_nonneg z]

private lemma norm_sub_rot60 (σ : ℝ) (hσ : σ ^ 2 = 1) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z - rot60 σ z‖ = ‖z‖ := by
  have hsq : ‖z - rot60 σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2]
    change (z 0 - rot60 σ z 0) ^ 2 + (z 1 - rot60 σ z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2
    rw [rot60_apply_zero, rot60_apply_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination ((z 0) ^ 2 + (z 1) ^ 2) * (1 / 4 * (σ ^ 2 * h3 + 3 * hσ))
  nlinarith [norm_nonneg (z - rot60 σ z), norm_nonneg z]

private lemma norm_sub_rot60_le (σ : ℝ) (hσ : σ ^ 2 = 1)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    ‖u - rot60 σ v‖ ≤ ‖w - u‖ + ‖w - v‖ + ‖w‖ := by
  have hdecomp : u - rot60 σ v = (u - w) + (w - rot60 σ w) + (rot60 σ w - rot60 σ v) := by
    abel
  calc
    ‖u - rot60 σ v‖
        = ‖(u - w) + (w - rot60 σ w) + (rot60 σ w - rot60 σ v)‖ := by rw [hdecomp]
    _ ≤ ‖(u - w) + (w - rot60 σ w)‖ + ‖rot60 σ w - rot60 σ v‖ := norm_add_le _ _
    _ ≤ (‖u - w‖ + ‖w - rot60 σ w‖) + ‖rot60 σ w - rot60 σ v‖ := by
      gcongr; exact norm_add_le _ _
    _ = ‖w - u‖ + ‖w‖ + ‖w - v‖ := by
      rw [norm_sub_rev u w, norm_sub_rot60 σ hσ w, rot60_sub, norm_rot60 σ hσ (w - v)]
    _ = ‖w - u‖ + ‖w - v‖ + ‖w‖ := by ring

private lemma norm_sq_sub_rot60 (σ : ℝ) (hσ : σ ^ 2 = 1)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - rot60 σ v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - (u 0 * v 0 + u 1 * v 1) + σ * Real.sqrt 3 * (u 0 * v 1 - u 1 * v 0) := by
  rw [norm_sq_fin2, norm_sq_fin2, norm_sq_fin2]
  change (u 0 - rot60 σ v 0) ^ 2 + (u 1 - rot60 σ v 1) ^ 2 = _
  rw [rot60_apply_zero, rot60_apply_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * (1 / 4 * (σ ^ 2 * h3 + 3 * hσ))

end OMA.P_mo_144081_R2_H1

theorem OMA.solution : OMA.R_mo_144081_R2.H1 := by
  intro a b c x hac hbc
  set u : EuclideanSpace ℝ (Fin 2) := a - c
  set v : EuclideanSpace ℝ (Fin 2) := b - c
  set w : EuclideanSpace ℝ (Fin 2) := x - c
  have hdist_ac : dist a c = ‖u‖ := dist_eq_norm a c
  have hdist_bc : dist b c = ‖v‖ := dist_eq_norm b c
  have hdist_ab : dist a b = ‖u - v‖ := by
    rw [dist_eq_norm]
    congr 1
    simp [u, v]
  have hdist_xa : dist x a = ‖w - u‖ := by
    rw [dist_eq_norm]
    congr 1
    simp [w, u]
  have hdist_xb : dist x b = ‖w - v‖ := by
    rw [dist_eq_norm]
    congr 1
    simp [w, v]
  have hdist_xc : dist x c = ‖w‖ := dist_eq_norm x c
  rw [hdist_ac, hdist_ab] at hac
  rw [hdist_bc, hdist_ab] at hbc
  rw [hdist_ac, hdist_bc, hdist_xa, hdist_xb, hdist_xc]
  set r : ℝ := ‖u‖
  set s : ℝ := ‖v‖
  set d : ℝ := u 0 * v 0 + u 1 * v 1
  set k : ℝ := u 0 * v 1 - u 1 * v 0
  have hr : 0 ≤ r := norm_nonneg u
  have hs : 0 ≤ s := norm_nonneg v
  have hr2 : r ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := OMA.P_mo_144081_R2_H1.norm_sq_fin2 u
  have hs2 : s ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := OMA.P_mo_144081_R2_H1.norm_sq_fin2 v
  have huv2 : ‖u - v‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * d := by
    rw [OMA.P_mo_144081_R2_H1.norm_sq_fin2]
    change (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = r ^ 2 + s ^ 2 - 2 * d
    rw [hr2, hs2]
    dsimp [d]
    ring
  have hlag : d ^ 2 + k ^ 2 = (r * s) ^ 2 := by
    have : (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
    rw [this, hr2, hs2]
    dsimp [d, k]
    ring
  have hd_le_s2 : 2 * d ≤ s ^ 2 := by
    have h1 : r ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith only [hac, hr]
    linarith only [h1, huv2]
  have hd_le_r2 : 2 * d ≤ r ^ 2 := by
    have h1 : s ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith only [hbc, hs]
    linarith only [h1, huv2]
  have hrs : 0 ≤ r * s := mul_nonneg hr hs
  have h2d_le_rs : 2 * d ≤ r * s := by
    rcases le_or_gt d 0 with hd0 | hd0
    · linarith only [hd0, hrs]
    · have hsq : (2 * d) ^ 2 ≤ (r * s) ^ 2 := by nlinarith only [hd0, hd_le_r2, hd_le_s2]
      nlinarith only [hsq, hd0, hrs]
  have hrs_add_d : 0 ≤ r * s + d := by
    have hsq : d ^ 2 ≤ (r * s) ^ 2 := by nlinarith only [hlag, sq_nonneg k]
    nlinarith only [hsq, hrs]
  have h3k2 : (r * s + d) ^ 2 ≤ 3 * k ^ 2 := by
    have hfac : 3 * k ^ 2 - (r * s + d) ^ 2 = 2 * (r * s + d) * (r * s - 2 * d) := by
      linear_combination 3 * hlag
    nlinarith only [hfac, hrs_add_d, h2d_le_rs]
  set σ : ℝ := if 0 ≤ k then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by
    dsimp [σ]
    split_ifs <;> norm_num
  have hσk_nonneg : 0 ≤ σ * k := by
    dsimp [σ]
    split_ifs with hk
    · linarith only [hk]
    · linarith only [hk]
  have hσk_sq : (σ * k) ^ 2 = k ^ 2 := by
    calc
      (σ * k) ^ 2 = σ ^ 2 * k ^ 2 := by ring
      _ = k ^ 2 := by rw [hσ2, one_mul]
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbound_k : r * s + d ≤ σ * Real.sqrt 3 * k := by
    have hsq : (r * s + d) ^ 2 ≤ (σ * Real.sqrt 3 * k) ^ 2 := by
      have : (σ * Real.sqrt 3 * k) ^ 2 = Real.sqrt 3 ^ 2 * (σ * k) ^ 2 := by ring
      rw [this, hsqrt3_sq, hσk_sq]
      exact h3k2
    have hnonneg : 0 ≤ σ * Real.sqrt 3 * k := by
      have : σ * Real.sqrt 3 * k = Real.sqrt 3 * (σ * k) := by ring
      rw [this]
      exact mul_nonneg hsqrt3_nonneg hσk_nonneg
    nlinarith only [hsq, hrs_add_d, hnonneg]
  have hrot_sq : (Real.sqrt 3 / 2 * (r + s)) ^ 2 ≤ ‖u - OMA.P_mo_144081_R2_H1.rot60 σ v‖ ^ 2 := by
    rw [OMA.P_mo_144081_R2_H1.norm_sq_sub_rot60 σ hσ2 u v]
    have h_lhs : (Real.sqrt 3 / 2 * (r + s)) ^ 2 = (3 / 4 : ℝ) * (r + s) ^ 2 := by
      calc
        (Real.sqrt 3 / 2 * (r + s)) ^ 2 = Real.sqrt 3 ^ 2 / 4 * (r + s) ^ 2 := by ring
        _ = (3 / 4 : ℝ) * (r + s) ^ 2 := by rw [hsqrt3_sq]
    rw [h_lhs]
    change (3 / 4 : ℝ) * (r + s) ^ 2 ≤ r ^ 2 + s ^ 2 - d + σ * Real.sqrt 3 * k
    nlinarith only [hbound_k, sq_nonneg (r - s)]
  have hrot_ge : Real.sqrt 3 / 2 * (r + s) ≤ ‖u - OMA.P_mo_144081_R2_H1.rot60 σ v‖ := by
    have hpos : 0 ≤ Real.sqrt 3 / 2 * (r + s) := by positivity
    nlinarith only [hrot_sq, hpos, norm_nonneg (u - OMA.P_mo_144081_R2_H1.rot60 σ v)]
  exact hrot_ge.trans (OMA.P_mo_144081_R2_H1.norm_sub_rot60_le σ hσ2 u v w)
