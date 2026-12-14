import OMAReductions.R_arxiv_2504_01181_R1

/-!
Proof of `OMA.R_arxiv_2504_01181_R1.H1`: Jung and Lew's constructive lower bound
for the planar algebraic connectivity of `K_{3,3}` (Section 7 of arXiv:2504.01181).

For the unique positive root `r` of `176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0`
(which lies in `(2/3, 3/4)`), we construct a one-parameter blow-up family of
embeddings of `K_{3,3}` based on a symmetric isosceles triangle:
  `L_0 = (0, s / c)`, `L_1 = (-1, 0)`, `L_2 = (1, 0)`,
  `R_i = L_i - t * u_i` (`t > 0`),
where `c = √r`, `s = √(1 - r)`, `p = √(3r - 2)`, `q = √(3(1 - r))`,
`x = c p - s q`, `y = s p + c q`, `u_0 = (0, 1)`, `u_1 = (x, y)`, `u_2 = (-x, y)`.

As `t → 0+`, the edge directions converge uniformly to limit unit directions `d_{ij}`
with an explicit `4 t` perturbation bound. The limiting quadratic energy form
decomposes into three orthogonal 3-variable blocks, each admitting an explicit
2-square sum-of-squares certificate above `2(1 - r) ‖w‖^2`, yielding a 6-square
algebraic identity for the full 9-variable form.

Credit: @bigdegenenergy
-/

open scoped BigOperators

namespace OMA.P_arxiv_2504_01181_R1_H1

open OMA.S_arxiv_2504_01181

/-- Base isosceles triangle vertices `L_0 = (0, s/c)`, `L_1 = (-1, 0)`, `L_2 = (1, 0)`. -/
private noncomputable def ptL (c s : ℝ) : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 0
  | 0, 1 => s / c
  | 1, 0 => -1
  | 1, 1 => 0
  | 2, 0 => 1
  | 2, 1 => 0

/-- Blow-up offset unit vectors `u_0 = (0, 1)`, `u_1 = (x, y)`, `u_2 = (-x, y)`. -/
private def vecU (x y : ℝ) : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => x
  | 1, 1 => y
  | 2, 0 => -x
  | 2, 1 => y

/-- Limiting unit direction matrix `d_{ij}` as `t → 0+`. -/
private def limDir (c s x y : ℝ) : Fin 3 → Fin 3 → Fin 2 → ℝ
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 0, 1, 0 => c
  | 0, 1, 1 => s
  | 0, 2, 0 => -c
  | 0, 2, 1 => s
  | 1, 0, 0 => -c
  | 1, 0, 1 => -s
  | 1, 1, 0 => x
  | 1, 1, 1 => y
  | 1, 2, 0 => -1
  | 1, 2, 1 => 0
  | 2, 0, 0 => c
  | 2, 0, 1 => -s
  | 2, 1, 0 => 1
  | 2, 1, 1 => 0
  | 2, 2, 0 => -x
  | 2, 2, 1 => y

/-- Blow-up embedding `L_i` on the left and `L_j - t * u_j` on the right. -/
private noncomputable def blowupEmb (c s x y t : ℝ) : Embedding
  | .inl i, k => ptL c s i k
  | .inr j, k => ptL c s j k - t * vecU x y j k

/-- Quadratic energy associated to an arbitrary direction array `d`. -/
private def dirEnergy (d : Fin 3 → Fin 3 → Fin 2 → ℝ) (w : EdgeWeights) : ℝ :=
  (∑ i : Fin 3, ∑ k : Fin 2, (∑ j : Fin 3, w i j * d i j k) ^ 2) +
  (∑ j : Fin 3, ∑ k : Fin 2, (∑ i : Fin 3, w i j * d i j k) ^ 2)

/-- Key algebraic relation for the positive root `r` of
`176 r^4 - 200 r^3 + 47 r^2 + 18 r - 9 = 0`. -/
private lemma key_root_relation {r c s p q x : ℝ}
    (hr1 : 2 / 3 < r) (hr2 : r < 3 / 4)
    (hpoly : 176 * r ^ 4 - 200 * r ^ 3 + 47 * r ^ 2 + 18 * r - 9 = 0)
    (hc : 0 < c) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (hc2 : c ^ 2 = r) (hs2 : s ^ 2 = 1 - r) (hp2 : p ^ 2 = 3 * r - 2) (hq2 : q ^ 2 = 3 * (1 - r))
    (hx : x = c * p - s * q) :
    2 * (2 * r - 1) * (r ^ 2 - x ^ 2) = 3 * (1 - r) ^ 2 := by
  set T1 : ℝ := (1 - r) * (20 * r ^ 2 - 19 * r + 3)
  set T2 : ℝ := 4 * (2 * r - 1) * (c * s * p * q)
  have hT1_neg : T1 < 0 := by
    have hfac : T1 = (1 - r) * ((4 * r - 3) * (5 * r - 1)) := by
      dsimp only [T1]; ring
    rw [hfac]
    have h1 : 0 < 1 - r := by linarith
    have h2 : 4 * r - 3 < 0 := by linarith
    have h3 : 0 < 5 * r - 1 := by linarith
    nlinarith
  have hT2_pos : 0 < T2 := by
    dsimp only [T2]
    have h1 : 0 < 2 * r - 1 := by linarith
    positivity
  have hsq : T1 ^ 2 - T2 ^ 2 = 0 := by
    have hcs : (c * s * p * q) ^ 2 = 3 * r * (3 * r - 2) * (1 - r) ^ 2 := by
      calc (c * s * p * q) ^ 2
          = c ^ 2 * s ^ 2 * p ^ 2 * q ^ 2 := by ring
        _ = r * (1 - r) * (3 * r - 2) * (3 * (1 - r)) := by rw [hc2, hs2, hp2, hq2]
        _ = 3 * r * (3 * r - 2) * (1 - r) ^ 2 := by ring
    dsimp only [T1, T2]
    calc ((1 - r) * (20 * r ^ 2 - 19 * r + 3)) ^ 2 -
          (4 * (2 * r - 1) * (c * s * p * q)) ^ 2
        = (1 - r) ^ 2 * (20 * r ^ 2 - 19 * r + 3) ^ 2 -
          16 * (2 * r - 1) ^ 2 * (c * s * p * q) ^ 2 := by ring
      _ = (1 - r) ^ 2 * (20 * r ^ 2 - 19 * r + 3) ^ 2 -
          16 * (2 * r - 1) ^ 2 * (3 * r * (3 * r - 2) * (1 - r) ^ 2) := by rw [hcs]
      _ = -(1 - r) ^ 2 * (176 * r ^ 4 - 200 * r ^ 3 + 47 * r ^ 2 + 18 * r - 9) := by ring
      _ = 0 := by rw [hpoly]; ring
  have hsum : T1 + T2 = 0 := by
    have hprod : (T1 - T2) * (T1 + T2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact h
  have hrel : 2 * (2 * r - 1) * (r ^ 2 - x ^ 2) - 3 * (1 - r) ^ 2 = T1 + T2 := by
    dsimp only [T1, T2]
    rw [hx]
    linear_combination
      -2 * (2 * r - 1) * p ^ 2 * hc2 - 2 * (2 * r - 1) * r * hp2
      - 2 * (2 * r - 1) * q ^ 2 * hs2 - 2 * (2 * r - 1) * (1 - r) * hq2
  linarith

/-- Orthogonal decomposition of the limiting energy into three 3-variable blocks,
followed by an explicit 6-square SOS lower bound `≥ 2 (1 - r) ‖w‖^2`. -/
private lemma limDir_energy_ge {r c s p q x y : ℝ}
    (hr1 : 2 / 3 < r) (hr2 : r < 3 / 4)
    (hc2 : c ^ 2 = r) (hs2 : s ^ 2 = 1 - r)
    (hp2 : p ^ 2 = 3 * r - 2) (hq2 : q ^ 2 = 3 * (1 - r))
    (hx : x = c * p - s * q) (hy : y = s * p + c * q)
    (hkey : 2 * (2 * r - 1) * (r ^ 2 - x ^ 2) = 3 * (1 - r) ^ 2)
    (w : EdgeWeights) :
    2 * (1 - r) * (∑ i : Fin 3, ∑ j : Fin 3, (w i j) ^ 2) ≤
      dirEnergy (limDir c s x y) w := by
  set s01 := w 0 1 + w 1 0
  set s02 := w 0 2 + w 2 0
  set s12 := w 1 2 + w 2 1
  set d01 := w 0 1 - w 1 0
  set d02 := w 0 2 - w 2 0
  set d12 := w 1 2 - w 2 1
  set wp := w 1 1 + w 2 2
  set wm := w 1 1 - w 2 2
  set dp := d01 + d02
  set dm := d01 - d02
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 * r - 1 := by linarith
  have h4r_pos : 0 < 4 * r - 1 := by linarith
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    rw [hx, hy]
    calc (c * p - s * q) ^ 2 + (s * p + c * q) ^ 2
        = (c ^ 2 + s ^ 2) * (p ^ 2 + q ^ 2) := by ring
      _ = (r + (1 - r)) * ((3 * r - 2) + 3 * (1 - r)) := by rw [hc2, hs2, hp2, hq2]
      _ = 1 := by ring
  have hcxsy : c * x + s * y = p := by
    rw [hx, hy]
    calc c * (c * p - s * q) + s * (s * p + c * q)
        = (c ^ 2 + s ^ 2) * p := by ring
      _ = (r + (1 - r)) * p := by rw [hc2, hs2]
      _ = p := by ring
  -- Expand the limiting energy into the three orthogonal blocks Q1, Q2, Q3.
  set Q1 : ℝ :=
    (c * (s01 - s02)) ^ 2 / 2 + (s * (s01 + s02)) ^ 2 / 2 +
    (-c * s01 - s12) ^ 2 / 2 + (-s * s01) ^ 2 / 2 +
    (c * s02 + s12) ^ 2 / 2 + (-s * s02) ^ 2 / 2
  set Q2 : ℝ :=
    2 * (w 0 0 + s * dp / 2) ^ 2 +
    (x * wp + c * dp / 2) ^ 2 +
    (y * wp + s * dp / 2) ^ 2
  set Q3 : ℝ :=
    c ^ 2 * dm ^ 2 / 2 +
    (x * wm + c * dm / 2 - d12) ^ 2 +
    (y * wm + s * dm / 2) ^ 2
  have hdecomp : dirEnergy (limDir c s x y) w = Q1 + Q2 + Q3 := by
    unfold dirEnergy
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, limDir]
    dsimp only [Q1, Q2, Q3, s01, s02, s12, d01, d02, d12, wp, wm, dp, dm]
    ring
  have hnorm :
      2 * (1 - r) * (∑ i : Fin 3, ∑ j : Fin 3, (w i j) ^ 2) =
        (1 - r) * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2) +
        (1 - r) * (2 * (w 0 0) ^ 2 + wp ^ 2 + dp ^ 2 / 2) +
        (1 - r) * (wm ^ 2 + dm ^ 2 / 2 + d12 ^ 2) := by
    simp only [Fin.sum_univ_three]
    dsimp only [s01, s02, s12, d01, d02, d12, wp, wm, dp, dm]
    ring
  -- Block 1: Q1 ≥ (1 - r) * (s01^2 + s02^2 + s12^2)
  have hQ1 : (1 - r) * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2) ≤ Q1 := by
    have h1 : Q1 - (1 - r) * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2) =
        (4 * r - 1) / 4 * (s01 - s02) ^ 2 +
        (1 / 4) * (s01 + s02 + 2 * c * s12) ^ 2 := by
      dsimp only [Q1]
      linear_combination
        (s01 ^ 2 - s01 * s02 + s02 ^ 2 - s12 ^ 2) * hc2 +
        (s01 ^ 2 + s01 * s02 + s02 ^ 2) * hs2
    have hnn : 0 ≤ (4 * r - 1) / 4 * (s01 - s02) ^ 2 +
        (1 / 4) * (s01 + s02 + 2 * c * s12) ^ 2 := by positivity
    linarith
  -- Block 2: Q2 ≥ (1 - r) * (2 * w00^2 + wp^2 + dp^2 / 2)
  have hQ2 : (1 - r) * (2 * (w 0 0) ^ 2 + wp ^ 2 + dp ^ 2 / 2) ≤ Q2 := by
    have h2 : 4 * r * (Q2 - (1 - r) * (2 * (w 0 0) ^ 2 + wp ^ 2 + dp ^ 2 / 2)) =
        2 * (2 * r * w 0 0 + s * dp) ^ 2 + (2 * r * wp + p * dp) ^ 2 := by
      dsimp only [Q2]
      linear_combination
        4 * r * wp ^ 2 * hxy + 4 * r * wp * dp * hcxsy
        + r * dp ^ 2 * hc2 + (3 * r - 2) * dp ^ 2 * hs2 - dp ^ 2 * hp2
    have hnn : 0 ≤ 2 * (2 * r * w 0 0 + s * dp) ^ 2 + (2 * r * wp + p * dp) ^ 2 := by
      positivity
    have hdiff : 0 ≤ Q2 - (1 - r) * (2 * (w 0 0) ^ 2 + wp ^ 2 + dp ^ 2 / 2) :=
      nonneg_of_mul_nonneg_right (h2.symm ▸ hnn) (by positivity)
    linarith
  -- Block 3: Q3 ≥ (1 - r) * (wm^2 + dm^2 / 2 + d12^2)
  have hQ3 : (1 - r) * (wm ^ 2 + dm ^ 2 / 2 + d12 ^ 2) ≤ Q3 := by
    have hcx_csq : c * x + c * s * q = r * p := by
      rw [hx]
      linear_combination p * hc2
    have hcsq2 : (c * s * q) ^ 2 = 3 * r * (1 - r) ^ 2 := by
      calc (c * s * q) ^ 2 = c ^ 2 * s ^ 2 * q ^ 2 := by ring
        _ = r * (1 - r) * (3 * (1 - r)) := by rw [hc2, hs2, hq2]
        _ = 3 * r * (1 - r) ^ 2 := by ring
    have h3 : 4 * r ^ 2 * (2 * r - 1) * (Q3 - (1 - r) * (wm ^ 2 + dm ^ 2 / 2 + d12 ^ 2)) =
        r * (2 * r - 1) * (2 * r * d12 - 2 * x * wm - c * dm) ^ 2 +
        2 * (r * (2 * r - 1) * dm + c * s * q * wm) ^ 2 := by
      dsimp only [Q3]
      linear_combination
        4 * r ^ 2 * (2 * r - 1) * wm ^ 2 * hxy
        + 4 * r ^ 2 * (2 * r - 1) * wm * dm * hcxsy
        - 4 * r * (2 * r - 1) * wm * dm * hcx_csq
        + 2 * r * wm ^ 2 * hkey
        - 2 * wm ^ 2 * hcsq2
        + r * (2 * r - 1) * (3 * r - 1) * dm ^ 2 * hc2
        + r ^ 2 * (2 * r - 1) * dm ^ 2 * hs2
    have hnn : 0 ≤ r * (2 * r - 1) * (2 * r * d12 - 2 * x * wm - c * dm) ^ 2 +
        2 * (r * (2 * r - 1) * dm + c * s * q * wm) ^ 2 := by positivity
    have hdiff : 0 ≤ Q3 - (1 - r) * (wm ^ 2 + dm ^ 2 / 2 + d12 ^ 2) :=
      nonneg_of_mul_nonneg_right (h3.symm ▸ hnn) (by positivity)
    linarith
  linarith

/-- Perturbation bound for normalizing `v + t * u` when `‖v‖ ≥ 1`, `‖u‖ = 1`, `0 < t ≤ 1/2`. -/
private lemma dir_perturb_bound {v0 v1 u0 u1 a t : ℝ}
    (ha : 1 ≤ a) (hv : v0 ^ 2 + v1 ^ 2 = a ^ 2)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |(v0 + t * u0) / Real.sqrt ((v0 + t * u0) ^ 2 + (v1 + t * u1) ^ 2) - v0 / a| ≤ 4 * t ∧
    |(v1 + t * u1) / Real.sqrt ((v0 + t * u0) ^ 2 + (v1 + t * u1) ^ 2) - v1 / a| ≤ 4 * t := by
  set b := Real.sqrt ((v0 + t * u0) ^ 2 + (v1 + t * u1) ^ 2)
  have ha_pos : 0 < a := by linarith
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = (v0 + t * u0) ^ 2 + (v1 + t * u1) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcs : (v0 * u0 + v1 * u1) ^ 2 ≤ a ^ 2 := by
    have h1 : (v0 ^ 2 + v1 ^ 2) * (u0 ^ 2 + u1 ^ 2) - (v0 * u0 + v1 * u1) ^ 2 =
        (v0 * u1 - v1 * u0) ^ 2 := by ring
    rw [hv, hu] at h1
    linarith [sq_nonneg (v0 * u1 - v1 * u0)]
  have hdot_abs : |v0 * u0 + v1 * u1| ≤ a := abs_le_of_sq_le_sq hcs ha_pos.le
  have hdot_lo : -a ≤ v0 * u0 + v1 * u1 := (abs_le.mp hdot_abs).1
  have hdot_hi : v0 * u0 + v1 * u1 ≤ a := (abs_le.mp hdot_abs).2
  have hb_exp : b ^ 2 = a ^ 2 + 2 * t * (v0 * u0 + v1 * u1) + t ^ 2 := by
    rw [hb_sq]
    linear_combination hv + t ^ 2 * hu
  have hb_lo_sq : (a - t) ^ 2 ≤ b ^ 2 := by
    have hmul : 2 * t * (-a) ≤ 2 * t * (v0 * u0 + v1 * u1) :=
      mul_le_mul_of_nonneg_left hdot_lo (by linarith)
    linarith [show (a - t) ^ 2 = a ^ 2 + 2 * t * (-a) + t ^ 2 by ring]
  have hb_hi_sq : b ^ 2 ≤ (a + t) ^ 2 := by
    have hmul : 2 * t * (v0 * u0 + v1 * u1) ≤ 2 * t * a :=
      mul_le_mul_of_nonneg_left hdot_hi (by linarith)
    linarith [show (a + t) ^ 2 = a ^ 2 + 2 * t * a + t ^ 2 by ring]
  have hb_lo : a - t ≤ b :=
    le_of_sq_le_sq hb_lo_sq hb_nonneg
  have hb_hi : b ≤ a + t :=
    le_of_sq_le_sq hb_hi_sq (by linarith)
  have hb_half : 1 / 2 ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  have hab_diff : |a - b| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoord : ∀ vk uk : ℝ, |vk| ≤ a → |uk| ≤ 1 →
      |(vk + t * uk) / b - vk / a| ≤ 4 * t := by
    intro vk uk hvk huk
    have heq : (vk + t * uk) / b - vk / a = ((a - b) * vk + a * t * uk) / (a * b) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos ha_pos hb_pos), div_le_iff₀ (mul_pos ha_pos hb_pos)]
    have htri : |(a - b) * vk + a * t * uk| ≤ |a - b| * |vk| + a * t * |uk| := by
      calc |(a - b) * vk + a * t * uk|
          ≤ |(a - b) * vk| + |a * t * uk| := abs_add_le _ _
        _ = |a - b| * |vk| + |a * t| * |uk| := by rw [abs_mul, abs_mul]
        _ = |a - b| * |vk| + a * t * |uk| := by rw [abs_of_pos (mul_pos ha_pos ht0)]
    have h1 : |a - b| * |vk| ≤ t * a :=
      mul_le_mul hab_diff hvk (abs_nonneg _) (le_of_lt ht0)
    have hat_pos : 0 < a * t := mul_pos ha_pos ht0
    have h2 : a * t * |uk| ≤ a * t := by
      calc a * t * |uk| ≤ a * t * 1 := mul_le_mul_of_nonneg_left huk hat_pos.le
        _ = a * t := mul_one _
    have h3 : 2 * (a * t) ≤ 4 * t * (a * b) := by
      have hdiff : 4 * t * (a * b) - 2 * (a * t) = 2 * (a * t) * (2 * b - 1) := by ring
      have hnn : 0 ≤ 2 * (a * t) * (2 * b - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hv0 : |v0| ≤ a := abs_le_of_sq_le_sq (by linarith [sq_nonneg v1]) ha_pos.le
  have hv1 : |v1| ≤ a := abs_le_of_sq_le_sq (by linarith [sq_nonneg v0]) ha_pos.le
  have hu0 : |u0| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg u1]) zero_le_one
  have hu1 : |u1| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg u0]) zero_le_one
  exact ⟨hcoord v0 u0 hv0 hu0, hcoord v1 u1 hv1 hu1⟩

/-- Every coordinate of `direction p i j k` has absolute value at most `1`. -/
private lemma abs_direction_le_one (p : Embedding) (i j : Fin 3) (k : Fin 2) :
    |direction p i j k| ≤ 1 := by
  unfold direction
  set d0 := p (.inl i) 0 - p (.inr j) 0
  set d1 := p (.inl i) 1 - p (.inr j) 1
  have hsum : ∑ ℓ : Fin 2, (p (.inl i) ℓ - p (.inr j) ℓ) ^ 2 = d0 ^ 2 + d1 ^ 2 := by
    simp only [Fin.sum_univ_two, d0, d1]
  rw [hsum]
  set r := Real.sqrt (d0 ^ 2 + d1 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = d0 ^ 2 + d1 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · rw [hr0, div_zero, abs_zero]; norm_num
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    fin_cases k
    · change |d0| ≤ r
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · change |d1| ≤ r
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every coordinate of `limDir c s x y i j k` has absolute value at most `1`. -/
private lemma abs_limDir_le_one {c s x y : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (i j : Fin 3) (k : Fin 2) :
    |limDir c s x y i j k| ≤ 1 := by
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hs : |s| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [limDir, hc, hs, hx, hy]

/-- Uniform `4 t` approximation of `direction (blowupEmb c s x y t)` to `limDir c s x y`. -/
private lemma blowup_direction_approx {r c s x y t : ℝ}
    (hr1 : 2 / 3 < r) (hr2 : r < 3 / 4)
    (hc : 0 < c) (hc2 : c ^ 2 = r) (hs2 : s ^ 2 = 1 - r) (hxy : x ^ 2 + y ^ 2 = 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (i j : Fin 3) (k : Fin 2) :
    |direction (blowupEmb c s x y t) i j k - limDir c s x y i j k| ≤ 4 * t := by
  have h1c : 1 ≤ 1 / c := by
    rw [le_div_iff₀ hc, one_mul]
    nlinarith
  have hnorm_sc : 1 ^ 2 + (s / c) ^ 2 = (1 / c) ^ 2 := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
    linarith
  have hnorm_sc_neg1 : (-1) ^ 2 + (s / c) ^ 2 = (1 / c) ^ 2 := by linarith
  have hnorm_sc_neg2 : (-1) ^ 2 + (-(s / c)) ^ 2 = (1 / c) ^ 2 := by linarith
  have hnorm_sc_neg3 : 1 ^ 2 + (-(s / c)) ^ 2 = (1 / c) ^ 2 := by linarith
  have hu0 : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  have hu1 : x ^ 2 + y ^ 2 = 1 := hxy
  have hu2 : (-x) ^ 2 + y ^ 2 = 1 := by linarith
  have h2sq : (-2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
  have h2sq' : (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
  have hsc_div : (s / c) / (1 / c) = s := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
  have hsc_div_neg : (-(s / c)) / (1 / c) = -s := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
  have h1_div : (1 : ℝ) / (1 / c) = c := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
  have h1_div_neg : (-1 : ℝ) / (1 / c) = -c := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
  unfold direction
  simp only [Fin.sum_univ_two, blowupEmb]
  fin_cases i <;> fin_cases j
  · -- (0, 0)
    have hsq : Real.sqrt ((0 - (0 - t * 0)) ^ 2 + (s / c - (s / c - t * 1)) ^ 2) = t := by
      have heq : (0 - (0 - t * 0)) ^ 2 + (s / c - (s / c - t * 1)) ^ 2 = t ^ 2 := by ring
      rw [heq, Real.sqrt_sq (le_of_lt ht0)]
    fin_cases k <;> simp only [ptL, vecU, limDir] <;> rw [hsq]
    · have h0 : (0 - (0 - t * 0)) / t - 0 = 0 := by
        have ht' : t ≠ 0 := ne_of_gt ht0; field_simp [ht']; ring
      rw [h0, abs_zero]; linarith
    · have h1 : (s / c - (s / c - t * 1)) / t - 1 = 0 := by
        have ht' : t ≠ 0 := ne_of_gt ht0; field_simp [ht']; ring
      rw [h1, abs_zero]; linarith
  · -- (0, 1)
    have hb := dir_perturb_bound h1c hnorm_sc hu1 ht0 ht1
    rw [h1_div, hsc_div] at hb
    have h0 : (0 : ℝ) - (-1 - t * x) = 1 + t * x := by ring
    have h1 : s / c - (0 - t * y) = s / c + t * y := by ring
    fin_cases k
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.1
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.2
  · -- (0, 2)
    have hb := dir_perturb_bound h1c hnorm_sc_neg1 hu2 ht0 ht1
    rw [h1_div_neg, hsc_div] at hb
    have h0 : (0 : ℝ) - (1 - t * -x) = -1 + t * -x := by ring
    have h1 : s / c - (0 - t * y) = s / c + t * y := by ring
    fin_cases k
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.1
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.2
  · -- (1, 0)
    have hb := dir_perturb_bound h1c hnorm_sc_neg2 hu0 ht0 ht1
    rw [h1_div_neg, hsc_div_neg] at hb
    have h0 : (-1 : ℝ) - (0 - t * 0) = -1 + t * 0 := by ring
    have h1 : (0 : ℝ) - (s / c - t * 1) = -(s / c) + t * 1 := by ring
    fin_cases k
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.1
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.2
  · -- (1, 1)
    have hsq : Real.sqrt ((-1 - (-1 - t * x)) ^ 2 + (0 - (0 - t * y)) ^ 2) = t := by
      have heq : (-1 - (-1 - t * x)) ^ 2 + (0 - (0 - t * y)) ^ 2 = t ^ 2 := by
        calc (-1 - (-1 - t * x)) ^ 2 + (0 - (0 - t * y)) ^ 2
            = t ^ 2 * (x ^ 2 + y ^ 2) := by ring
          _ = t ^ 2 := by rw [hxy]; ring
      rw [heq, Real.sqrt_sq (le_of_lt ht0)]
    fin_cases k <;> simp only [ptL, vecU, limDir] <;> rw [hsq]
    · have h0 : (-1 - (-1 - t * x)) / t - x = 0 := by
        have ht' : t ≠ 0 := ne_of_gt ht0; field_simp [ht']; ring
      rw [h0, abs_zero]; linarith
    · have h1 : (0 - (0 - t * y)) / t - y = 0 := by
        have ht' : t ≠ 0 := ne_of_gt ht0; field_simp [ht']; ring
      rw [h1, abs_zero]; linarith
  · -- (1, 2)
    have hb := dir_perturb_bound (by norm_num : (1 : ℝ) ≤ 2) h2sq hu2 ht0 ht1
    have hdiv1 : (-2 : ℝ) / 2 = -1 := by norm_num
    have hdiv2 : (0 : ℝ) / 2 = 0 := by norm_num
    rw [hdiv1, hdiv2] at hb
    have h0 : (-1 : ℝ) - (1 - t * -x) = -2 + t * -x := by ring
    have h1 : (0 : ℝ) - (0 - t * y) = 0 + t * y := by ring
    fin_cases k
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.1
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.2
  · -- (2, 0)
    have hb := dir_perturb_bound h1c hnorm_sc_neg3 hu0 ht0 ht1
    rw [h1_div, hsc_div_neg] at hb
    have h0 : (1 : ℝ) - (0 - t * 0) = 1 + t * 0 := by ring
    have h1 : (0 : ℝ) - (s / c - t * 1) = -(s / c) + t * 1 := by ring
    fin_cases k
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.1
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.2
  · -- (2, 1)
    have hb := dir_perturb_bound (by norm_num : (1 : ℝ) ≤ 2) h2sq' hu1 ht0 ht1
    have hdiv1 : (2 : ℝ) / 2 = 1 := by norm_num
    have hdiv2 : (0 : ℝ) / 2 = 0 := by norm_num
    rw [hdiv1, hdiv2] at hb
    have h0 : (1 : ℝ) - (-1 - t * x) = 2 + t * x := by ring
    have h1 : (0 : ℝ) - (0 - t * y) = 0 + t * y := by ring
    fin_cases k
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.1
    · simp only [ptL, vecU, limDir, h0, h1]; exact hb.2
  · -- (2, 2)
    have hsq : Real.sqrt ((1 - (1 - t * -x)) ^ 2 + (0 - (0 - t * y)) ^ 2) = t := by
      have heq : (1 - (1 - t * -x)) ^ 2 + (0 - (0 - t * y)) ^ 2 = t ^ 2 := by
        calc (1 - (1 - t * -x)) ^ 2 + (0 - (0 - t * y)) ^ 2
            = t ^ 2 * (x ^ 2 + y ^ 2) := by ring
          _ = t ^ 2 := by rw [hxy]; ring
      rw [heq, Real.sqrt_sq (le_of_lt ht0)]
    fin_cases k <;> simp only [ptL, vecU, limDir] <;> rw [hsq]
    · have h0 : (1 - (1 - t * -x)) / t - -x = 0 := by
        have ht' : t ≠ 0 := ne_of_gt ht0; field_simp [ht']; ring
      rw [h0, abs_zero]; linarith
    · have h1 : (0 - (0 - t * y)) / t - y = 0 := by
        have ht' : t ≠ 0 := ne_of_gt ht0; field_simp [ht']; ring
      rw [h1, abs_zero]; linarith

/-- Difference of squares of two 3-term weighted sums with bounded weights and entries. -/
private lemma sq_sum3_diff_bound {w a b : Fin 3 → ℝ} {δ : ℝ}
    (hw : ∀ j, |w j| ≤ 1) (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    (hab : ∀ j, |a j - b j| ≤ δ) (hδ : 0 ≤ δ) :
    |(∑ j : Fin 3, w j * a j) ^ 2 - (∑ j : Fin 3, w j * b j) ^ 2| ≤ 18 * δ := by
  set A := ∑ j : Fin 3, w j * a j
  set B := ∑ j : Fin 3, w j * b j
  have hA : |A| ≤ 3 := by
    calc |A| ≤ ∑ j : Fin 3, |w j * a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          exact mul_le_one₀ (hw j) (abs_nonneg _) (ha j)
      _ = 3 := by norm_num
  have hB : |B| ≤ 3 := by
    calc |B| ≤ ∑ j : Fin 3, |w j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          exact mul_le_one₀ (hw j) (abs_nonneg _) (hb j)
      _ = 3 := by norm_num
  have hAB : |A - B| ≤ 3 * δ := by
    have hsub : A - B = ∑ j : Fin 3, w j * (a j - b j) := by
      dsimp only [A, B]
      rw [← Finset.sum_sub_distrib]
      congr 1; ext j; ring
    rw [hsub]
    calc |∑ j : Fin 3, w j * (a j - b j)|
        ≤ ∑ j : Fin 3, |w j * (a j - b j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, δ := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          calc |w j| * |a j - b j| ≤ 1 * δ := mul_le_mul (hw j) (hab j) (abs_nonneg _) zero_le_one
            _ = δ := one_mul δ
      _ = 3 * δ := by norm_num
  have hApB : |A + B| ≤ 6 := by
    calc |A + B| ≤ |A| + |B| := abs_add_le A B
      _ ≤ 3 + 3 := add_le_add hA hB
      _ = 6 := by norm_num
  calc |A ^ 2 - B ^ 2| = |(A - B) * (A + B)| := by ring_nf
    _ = |A - B| * |A + B| := abs_mul _ _
    _ ≤ (3 * δ) * 6 := mul_le_mul hAB hApB (abs_nonneg _) (by positivity)
    _ = 18 * δ := by ring

/-- Uniform `864 t` bound between the blow-up energy and the limiting energy on unit weights. -/
private lemma energy_diff_bound {d1 d2 : Fin 3 → Fin 3 → Fin 2 → ℝ} {t : ℝ}
    (hd1 : ∀ i j k, |d1 i j k| ≤ 1) (hd2 : ∀ i j k, |d2 i j k| ≤ 1)
    (hdiff : ∀ i j k, |d1 i j k - d2 i j k| ≤ 4 * t) (ht : 0 ≤ t)
    {w : EdgeWeights} (hw_norm : (∑ i : Fin 3, ∑ j : Fin 3, (w i j) ^ 2) = 1) :
    |dirEnergy d1 w - dirEnergy d2 w| ≤ 864 * t := by
  have hw_le : ∀ i j : Fin 3, |w i j| ≤ 1 := by
    intro i j
    have hsq_le : (w i j) ^ 2 ≤ 1 := by
      have h1 : (w i j) ^ 2 ≤ ∑ j' : Fin 3, (w i j') ^ 2 :=
        Finset.single_le_sum (fun j' _ => sq_nonneg (w i j')) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin 3, (w i j') ^ 2) ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (w i' j') ^ 2 :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg (w i' j')))
          (Finset.mem_univ i)
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hrow : ∀ i : Fin 3, ∀ k : Fin 2,
      |(∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2| ≤
        72 * t := by
    intro i k
    have h := sq_sum3_diff_bound (w := fun j => w i j) (a := fun j => d1 i j k)
      (b := fun j => d2 i j k) (δ := 4 * t)
      (fun j => hw_le i j) (fun j => hd1 i j k) (fun j => hd2 i j k)
      (fun j => hdiff i j k) (by linarith)
    linarith
  have hcol : ∀ j : Fin 3, ∀ k : Fin 2,
      |(∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2| ≤
        72 * t := by
    intro j k
    have h := sq_sum3_diff_bound (w := fun i => w i j) (a := fun i => d1 i j k)
      (b := fun i => d2 i j k) (δ := 4 * t)
      (fun i => hw_le i j) (fun i => hd1 i j k) (fun i => hd2 i j k)
      (fun i => hdiff i j k) (by linarith)
    linarith
  unfold dirEnergy
  have hsub :
      ((∑ i : Fin 3, ∑ k : Fin 2, (∑ j : Fin 3, w i j * d1 i j k) ^ 2) +
       (∑ j : Fin 3, ∑ k : Fin 2, (∑ i : Fin 3, w i j * d1 i j k) ^ 2)) -
      ((∑ i : Fin 3, ∑ k : Fin 2, (∑ j : Fin 3, w i j * d2 i j k) ^ 2) +
       (∑ j : Fin 3, ∑ k : Fin 2, (∑ i : Fin 3, w i j * d2 i j k) ^ 2)) =
      (∑ i : Fin 3, ∑ k : Fin 2,
        ((∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2)) +
      (∑ j : Fin 3, ∑ k : Fin 2,
        ((∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2)) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have h1 : |∑ i : Fin 3, ∑ k : Fin 2,
      ((∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2)| ≤ 432 * t := by
    calc |∑ i : Fin 3, ∑ k : Fin 2,
          ((∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2)|
        ≤ ∑ i : Fin 3, |∑ k : Fin 2,
          ((∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ k : Fin 2,
          |(∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 2, (72 * t) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hrow i k))
      _ = 432 * t := by norm_num; ring
  have h2 : |∑ j : Fin 3, ∑ k : Fin 2,
      ((∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2)| ≤ 432 * t := by
    calc |∑ j : Fin 3, ∑ k : Fin 2,
          ((∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2)|
        ≤ ∑ j : Fin 3, |∑ k : Fin 2,
          ((∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, ∑ k : Fin 2,
          |(∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2| :=
            Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 2, (72 * t) :=
            Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hcol j k))
      _ = 432 * t := by norm_num; ring
  calc |(∑ i : Fin 3, ∑ k : Fin 2,
          ((∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2)) +
        (∑ j : Fin 3, ∑ k : Fin 2,
          ((∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2))|
      ≤ |∑ i : Fin 3, ∑ k : Fin 2,
          ((∑ j : Fin 3, w i j * d1 i j k) ^ 2 - (∑ j : Fin 3, w i j * d2 i j k) ^ 2)| +
        |∑ j : Fin 3, ∑ k : Fin 2,
          ((∑ i : Fin 3, w i j * d1 i j k) ^ 2 - (∑ i : Fin 3, w i j * d2 i j k) ^ 2)| :=
          abs_add_le _ _
    _ ≤ 432 * t + 432 * t := add_le_add h1 h2
    _ = 864 * t := by ring

end OMA.P_arxiv_2504_01181_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_01181_R1.H1 := by
  intro root hpos hpoly ε hε
  obtain ⟨hr1, hr2⟩ := OMA.R_arxiv_2504_01181_R1.pos_root_bounds hpos hpoly
  set c := Real.sqrt root
  set s := Real.sqrt (1 - root)
  set p := Real.sqrt (3 * root - 2)
  set q := Real.sqrt (3 * (1 - root))
  set x := c * p - s * q
  set y := s * p + c * q
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hp : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hc2 : c ^ 2 = root := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = 1 - root := Real.sq_sqrt (by linarith)
  have hp2 : p ^ 2 = 3 * root - 2 := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = 3 * (1 - root) := Real.sq_sqrt (by linarith)
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    calc (c * p - s * q) ^ 2 + (s * p + c * q) ^ 2
        = (c ^ 2 + s ^ 2) * (p ^ 2 + q ^ 2) := by ring
      _ = (root + (1 - root)) * ((3 * root - 2) + 3 * (1 - root)) := by rw [hc2, hs2, hp2, hq2]
      _ = 1 := by ring
  have hkey : 2 * (2 * root - 1) * (root ^ 2 - x ^ 2) = 3 * (1 - root) ^ 2 :=
    OMA.P_arxiv_2504_01181_R1_H1.key_root_relation hr1 hr2 hpoly hc hs hp hq hc2 hs2 hp2 hq2 rfl
  set t := min (1 / 2 : ℝ) (ε / 864)
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have htε : 864 * t ≤ ε := by
    have hle : t ≤ ε / 864 := min_le_right _ _
    linarith
  refine ⟨OMA.P_arxiv_2504_01181_R1_H1.blowupEmb c s x y t, ?_⟩
  unfold OMA.S_arxiv_2504_01181.lowerEigenvalue
  apply le_csInf
  · let w0 : OMA.S_arxiv_2504_01181.EdgeWeights := fun i j =>
      match i, j with
      | 0, 0 => 1
      | _, _ => 0
    refine ⟨OMA.S_arxiv_2504_01181.energy (OMA.P_arxiv_2504_01181_R1_H1.blowupEmb c s x y t) w0,
      ⟨w0, ?_, rfl⟩⟩
    simp only [Fin.sum_univ_three, w0]
    norm_num
  · rintro val ⟨w, hw_norm, rfl⟩
    have hlim : 2 * (1 - root) ≤
        OMA.P_arxiv_2504_01181_R1_H1.dirEnergy
          (OMA.P_arxiv_2504_01181_R1_H1.limDir c s x y) w := by
      have h := OMA.P_arxiv_2504_01181_R1_H1.limDir_energy_ge hr1 hr2 hc2 hs2 hp2 hq2 rfl rfl hkey w
      rw [hw_norm, mul_one] at h
      exact h
    have hdiff : |OMA.P_arxiv_2504_01181_R1_H1.dirEnergy
        (OMA.S_arxiv_2504_01181.direction (OMA.P_arxiv_2504_01181_R1_H1.blowupEmb c s x y t)) w -
      OMA.P_arxiv_2504_01181_R1_H1.dirEnergy
        (OMA.P_arxiv_2504_01181_R1_H1.limDir c s x y) w| ≤ 864 * t :=
      OMA.P_arxiv_2504_01181_R1_H1.energy_diff_bound
        (fun i j k => OMA.P_arxiv_2504_01181_R1_H1.abs_direction_le_one _ i j k)
        (fun i j k => OMA.P_arxiv_2504_01181_R1_H1.abs_limDir_le_one hcs hxy i j k)
        (fun i j k => OMA.P_arxiv_2504_01181_R1_H1.blowup_direction_approx
          hr1 hr2 hc hc2 hs2 hxy ht0 ht1 i j k)
        (le_of_lt ht0) hw_norm
    have heq : OMA.S_arxiv_2504_01181.energy
        (OMA.P_arxiv_2504_01181_R1_H1.blowupEmb c s x y t) w =
      OMA.P_arxiv_2504_01181_R1_H1.dirEnergy
        (OMA.S_arxiv_2504_01181.direction (OMA.P_arxiv_2504_01181_R1_H1.blowupEmb c s x y t)) w :=
      rfl
    rw [heq]
    have hlow := (abs_le.mp hdiff).1
    linarith
