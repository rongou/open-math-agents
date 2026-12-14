import OMAReductions.R_mo_460021_R1

namespace OMA.P_mo_460021_R1_H1

open OMA.S_mo_460021 Real

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (b - a)]

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : b ^ 2 < a ^ 2) : b < a := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

private lemma abs_le_of_sq_add_sq_le {x y R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    |x| ≤ R := by
  rw [abs_le]
  have h1 : x ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg y]
  exact ⟨by nlinarith [sq_nonneg (x + R)], by nlinarith [sq_nonneg (R - x)]⟩

private lemma abs_snd_le_of_sq_add_sq_le {x y R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    |y| ≤ R :=
  abs_le_of_sq_add_sq_le (y := x) hR (by linarith)

private lemma center_abs_le {c r e R₀ R_max : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ R_max) (hm : |c + r * e| ≤ R₀) (he : |e| ≤ 1) :
    |c| ≤ R₀ + R_max := by
  rw [abs_le] at hm he ⊢
  have hre1 : r * (-1) ≤ r * e := mul_le_mul_of_nonneg_left he.1 hr0
  have hre2 : r * e ≤ r * 1 := mul_le_mul_of_nonneg_left he.2 hr0
  exact ⟨by linarith, by linarith⟩

private lemma orthonormal_cols {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hb : b₁ ^ 2 + b₂ ^ 2 = 1) (hab : a₁ * b₁ + a₂ * b₂ = 0) :
    (a₁ ^ 2 + b₁ ^ 2 = 1) ∧ (a₂ ^ 2 + b₂ ^ 2 = 1) ∧ (a₁ * a₂ + b₁ * b₂ = 0) := by
  have hsum : (a₁ ^ 2 + b₁ ^ 2 - 1) ^ 2 + (a₂ ^ 2 + b₂ ^ 2 - 1) ^ 2 +
      2 * (a₁ * a₂ + b₁ * b₂) ^ 2 = 0 := by
    calc (a₁ ^ 2 + b₁ ^ 2 - 1) ^ 2 + (a₂ ^ 2 + b₂ ^ 2 - 1) ^ 2 + 2 * (a₁ * a₂ + b₁ * b₂) ^ 2
        = (a₁ ^ 2 + a₂ ^ 2 - 1) ^ 2 + (b₁ ^ 2 + b₂ ^ 2 - 1) ^ 2 +
          2 * (a₁ * b₁ + a₂ * b₂) ^ 2 := by ring
      _ = 0 := by rw [ha, hb, hab]; norm_num
  have h1 : (a₁ ^ 2 + b₁ ^ 2 - 1) ^ 2 ≤ 0 := by
    linarith [sq_nonneg (a₂ ^ 2 + b₂ ^ 2 - 1), sq_nonneg (a₁ * a₂ + b₁ * b₂)]
  have h2 : (a₂ ^ 2 + b₂ ^ 2 - 1) ^ 2 ≤ 0 := by
    linarith [sq_nonneg (a₁ ^ 2 + b₁ ^ 2 - 1), sq_nonneg (a₁ * a₂ + b₁ * b₂)]
  have h3 : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ 0 := by
    linarith [sq_nonneg (a₁ ^ 2 + b₁ ^ 2 - 1), sq_nonneg (a₂ ^ 2 + b₂ ^ 2 - 1)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))),
    sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _))⟩

private lemma orthonormal_parseval {e_par e_perp : Point}
    (ha : e_par.1 ^ 2 + e_par.2 ^ 2 = 1)
    (hb : e_perp.1 ^ 2 + e_perp.2 ^ 2 = 1)
    (hab : e_par.1 * e_perp.1 + e_par.2 * e_perp.2 = 0)
    (dx dy : ℝ) :
    (dx * e_par.1 + dy * e_par.2) ^ 2 + (dx * e_perp.1 + dy * e_perp.2) ^ 2 =
      dx ^ 2 + dy ^ 2 := by
  obtain ⟨hc1, hc2, hc12⟩ := orthonormal_cols ha hb hab
  linear_combination dx ^ 2 * hc1 + dy ^ 2 * hc2 + 2 * dx * dy * hc12

private lemma orthonormal_reconstruct {e_par e_perp : Point}
    (ha : e_par.1 ^ 2 + e_par.2 ^ 2 = 1)
    (hb : e_perp.1 ^ 2 + e_perp.2 ^ 2 = 1)
    (hab : e_par.1 * e_perp.1 + e_par.2 * e_perp.2 = 0)
    (dx dy : ℝ) :
    ((dx * e_par.1 + dy * e_par.2) * e_par.1 +
     (dx * e_perp.1 + dy * e_perp.2) * e_perp.1 = dx) ∧
    ((dx * e_par.1 + dy * e_par.2) * e_par.2 +
     (dx * e_perp.1 + dy * e_perp.2) * e_perp.2 = dy) := by
  obtain ⟨hc1, hc2, hc12⟩ := orthonormal_cols ha hb hab
  exact ⟨by linear_combination dx * hc1 + dy * hc12,
         by linear_combination dy * hc2 + dx * hc12⟩

private lemma cheb_cos (x : ℝ) (m : ℕ) : cheb (cos x) m = cos ((m : ℝ) * x) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more m h₀ h₁ =>
    rw [cheb, h₀, h₁]
    push_cast
    have hadd : ((m : ℝ) + 2) * x = ((m : ℝ) + 1) * x + x := by ring
    have hsub : (m : ℝ) * x = ((m : ℝ) + 1) * x - x := by ring
    conv_lhs => rw [hsub]
    rw [hadd, cos_add, cos_sub]
    ring

private lemma region_combo3 {n : ℕ} (p : Fin n → Halfplane) {x y z : Point}
    (hx : region p x) (hy : region p y) (hz : region p z)
    {c₁ c₂ c₃ : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hc3 : 0 ≤ c₃)
    (hsum : c₁ + c₂ + c₃ = 1) :
    region p (c₁ * x.1 + c₂ * y.1 + c₃ * z.1, c₁ * x.2 + c₂ * y.2 + c₃ * z.2) := by
  intro i
  have h1 := mul_le_mul_of_nonneg_left (hx i) hc1
  have h2 := mul_le_mul_of_nonneg_left (hy i) hc2
  have h3 := mul_le_mul_of_nonneg_left (hz i) hc3
  dsimp only at h1 h2 h3 ⊢
  calc (p i).1 * (c₁ * x.1 + c₂ * y.1 + c₃ * z.1) +
      (p i).2.1 * (c₁ * x.2 + c₂ * y.2 + c₃ * z.2)
      = c₁ * ((p i).1 * x.1 + (p i).2.1 * x.2) +
        c₂ * ((p i).1 * y.1 + (p i).2.1 * y.2) +
        c₃ * ((p i).1 * z.1 + (p i).2.1 * z.2) := by ring
    _ ≤ c₁ * (p i).2.2 + c₂ * (p i).2.2 + c₃ * (p i).2.2 := by linarith
    _ = (p i).2.2 := by linear_combination (p i).2.2 * hsum

private lemma region_combo2 {n : ℕ} (p : Fin n → Halfplane) {x y : Point}
    (hx : region p x) (hy : region p y)
    {c₁ c₂ : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    region p (c₁ * x.1 + c₂ * y.1, c₁ * x.2 + c₂ * y.2) := by
  have h3 := region_combo3 p hx hy hy hc1 hc2 (le_refl (0 : ℝ)) (by linarith)
  simpa using h3

private lemma region_isClosed {n : ℕ} (p : Fin n → Halfplane) :
    IsClosed {z : Point | region p z} := by
  have heq : {z : Point | region p z} =
      ⋂ i : Fin n, {z : Point | (p i).1 * z.1 + (p i).2.1 * z.2 ≤ (p i).2.2} := by
    ext z
    simp [region]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  fun_prop

private lemma capFits_cos_iff_param (P : Point → Prop) (c e : Point)
    (he : e.1 ^ 2 + e.2 ^ 2 = 1) (r a : ℝ) (ha0 : 0 < a) (hapi : a ≤ π) :
    capFits P c e r (cos a) ↔
      ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        P (c.1 + r * (cos (τ * a) * e.1 - sin (τ * a) * e.2),
           c.2 + r * (cos (τ * a) * e.2 + sin (τ * a) * e.1)) := by
  constructor
  · intro hcap τ hτ
    let u : Point := (cos (τ * a) * e.1 - sin (τ * a) * e.2,
      cos (τ * a) * e.2 + sin (τ * a) * e.1)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      calc u.1 ^ 2 + u.2 ^ 2
          = (cos (τ * a) ^ 2 + sin (τ * a) ^ 2) * (e.1 ^ 2 + e.2 ^ 2) := by
              dsimp only [u]; ring
        _ = 1 := by rw [cos_sq_add_sin_sq, he, mul_one]
    have hdot : e.1 * u.1 + e.2 * u.2 = cos (τ * a) := by
      dsimp only [u]
      linear_combination cos (τ * a) * he
    have habs_τ : |τ| ≤ 1 := abs_le.mpr hτ
    have habs_le : |τ * a| ≤ a := by
      rw [abs_mul, abs_of_pos ha0]
      calc |τ| * a ≤ 1 * a := mul_le_mul_of_nonneg_right habs_τ ha0.le
        _ = a := one_mul a
    have hcos : cos a ≤ cos (τ * a) := by
      rw [← cos_abs (τ * a)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hapi habs_le
    exact hcap u hu (hdot.symm ▸ hcos)
  · intro hparam u hu hb
    let x : ℝ := e.1 * u.1 + e.2 * u.2
    let y : ℝ := -e.2 * u.1 + e.1 * u.2
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      calc x ^ 2 + y ^ 2
          = (e.1 ^ 2 + e.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by
              dsimp only [x, y]; ring
        _ = 1 := by rw [he, hu, mul_one]
    have hx_abs : |x| ≤ 1 := abs_le_of_sq_add_sq_le (by norm_num) (by rw [hxy]; norm_num)
    have hx_bd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx_abs
    have hu1 : x * e.1 - y * e.2 = u.1 := by
      dsimp only [x, y]; linear_combination u.1 * he
    have hu2 : x * e.2 + y * e.1 = u.2 := by
      dsimp only [x, y]; linear_combination u.2 * he
    let ψ : ℝ := arccos x
    have hψ0 : 0 ≤ ψ := arccos_nonneg x
    have hψ_le_a : ψ ≤ a := by
      have h1 := arccos_le_arccos (show cos a ≤ x from hb)
      rwa [arccos_cos ha0.le hapi] at h1
    have hcos_ψ : cos ψ = x := cos_arccos hx_bd.1 hx_bd.2
    have hsin_sq : sin ψ ^ 2 = y ^ 2 := by
      have hcs := cos_sq_add_sin_sq ψ
      rw [hcos_ψ] at hcs
      linarith
    have hfac : (y - sin ψ) * (y + sin ψ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hy_pos | hy_neg
    · have hy : y = sin ψ := sub_eq_zero.mp hy_pos
      let τ : ℝ := ψ / a
      have hτ0 : 0 ≤ τ := div_nonneg hψ0 ha0.le
      have hτ1 : τ ≤ 1 := (div_le_one ha0).mpr hψ_le_a
      have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hτ1⟩
      have hτa : τ * a = ψ := div_mul_cancel₀ ψ ha0.ne'
      have hp := hparam τ hτ_mem
      rw [hτa, hcos_ψ, ← hy, hu1, hu2] at hp
      exact hp
    · have hy : y = -sin ψ := eq_neg_of_add_eq_zero_left hy_neg
      let τ : ℝ := -(ψ / a)
      have hτ0 : 0 ≤ ψ / a := div_nonneg hψ0 ha0.le
      have hτ1 : ψ / a ≤ 1 := (div_le_one ha0).mpr hψ_le_a
      have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hτa : τ * a = -ψ := by
        dsimp only [τ]
        rw [neg_mul, div_mul_cancel₀ ψ ha0.ne']
      have hp := hparam τ hτ_mem
      rw [hτa, cos_neg, sin_neg, hcos_ψ, ← hy, hu1, hu2] at hp
      exact hp

private lemma sin_mul_lt_mul_sin (m : ℕ) (hm : 2 ≤ m) {β : ℝ}
    (hβ0 : 0 < β) (hmβ : (m : ℝ) * β ≤ π / 2) :
    sin ((m : ℝ) * β) < (m : ℝ) * sin β := by
  induction m, hm using Nat.le_induction with
  | base =>
    push_cast at hmβ ⊢
    have hβ_lt_pi2 : β < π / 2 := by linarith
    have hβ_lt_pi : β < π := by linarith [pi_pos]
    have hsin_pos : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 hβ_lt_pi
    have hcos_lt1 : cos β < 1 := by
      have h := strictAntiOn_cos
        (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_refl 0, pi_pos.le⟩)
        (show β ∈ Set.Icc 0 π from ⟨hβ0.le, hβ_lt_pi.le⟩) hβ0
      rwa [cos_zero] at h
    rw [sin_two_mul]
    calc 2 * sin β * cos β = (2 * sin β) * cos β := by ring
      _ < (2 * sin β) * 1 := mul_lt_mul_of_pos_left hcos_lt1 (by linarith)
      _ = 2 * sin β := mul_one _
  | succ k hk ih =>
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at hmβ ⊢
    have hkβ_le : (k : ℝ) * β ≤ π / 2 := by nlinarith
    have hih : sin ((k : ℝ) * β) < (k : ℝ) * sin β := ih hkβ_le
    have hβ_lt_pi2 : β < π / 2 := by nlinarith
    have hβ_lt_pi : β < π := by linarith [pi_pos]
    have hsin_pos : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 hβ_lt_pi
    have hcos_lt1 : cos β < 1 := by
      have h := strictAntiOn_cos
        (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_refl 0, pi_pos.le⟩)
        (show β ∈ Set.Icc 0 π from ⟨hβ0.le, hβ_lt_pi.le⟩) hβ0
      rwa [cos_zero] at h
    have hkβ_pos : 0 < (k : ℝ) * β := mul_pos (by linarith) hβ0
    have hkβ_lt_pi : (k : ℝ) * β < π := by linarith [pi_pos]
    have hsin_k_pos : 0 < sin ((k : ℝ) * β) :=
      sin_pos_of_pos_of_lt_pi hkβ_pos hkβ_lt_pi
    have hcos_k_le1 : cos ((k : ℝ) * β) ≤ 1 := cos_le_one _
    rw [add_mul, one_mul, sin_add]
    have h1 : sin ((k : ℝ) * β) * cos β < sin ((k : ℝ) * β) * 1 :=
      mul_lt_mul_of_pos_left hcos_lt1 hsin_k_pos
    have h2 : cos ((k : ℝ) * β) * sin β ≤ 1 * sin β :=
      mul_le_mul_of_nonneg_right hcos_k_le1 hsin_pos.le
    linarith

private lemma isosceles_arc_witness {n : ℕ} (p : Fin n → Halfplane)
    {u₀ v₀ p_apex e_par e_perp : Point} {D h : ℝ}
    (hu₀ : region p u₀) (hv₀ : region p v₀) (hp_apex : region p p_apex)
    (hD_pos : 0 < D) (hh_pos : 0 < h)
    (he_par_unit : e_par.1 ^ 2 + e_par.2 ^ 2 = 1)
    (he_perp_unit : e_perp.1 ^ 2 + e_perp.2 ^ 2 = 1)
    (horth : e_par.1 * e_perp.1 + e_par.2 * e_perp.2 = 0)
    (hvu1 : v₀.1 - u₀.1 = D * e_par.1)
    (hvu2 : v₀.2 - u₀.2 = D * e_par.2)
    (hp_apex_eq : p_apex = (u₀.1 + (D / 2) * e_par.1 + h * e_perp.1,
                            u₀.2 + (D / 2) * e_par.2 + h * e_perp.2)) :
    ∃ A_wit : CircularArc,
      Fits (region p) A_wit ∧ A_wit.a ≤ π / 2 ∧ 2 * A_wit.r * sin A_wit.a = D := by
  let S : ℝ := √(D ^ 2 + 4 * h ^ 2)
  have hS_sq : S ^ 2 = D ^ 2 + 4 * h ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt_D : D < S :=
    lt_of_sq_lt_sq_nonneg (Real.sqrt_nonneg _) (by linarith [hS_sq, sq_pos_of_pos hh_pos])
  have hS_pos : 0 < S := lt_trans hD_pos hS_gt_D
  let c₀ : ℝ := D / S
  have hc₀_pos : 0 < c₀ := div_pos hD_pos hS_pos
  have hc₀_lt1 : c₀ < 1 := (div_lt_one hS_pos).mpr hS_gt_D
  let a₀ : ℝ := arccos c₀
  have ha₀_pos : 0 < a₀ := arccos_pos.mpr hc₀_lt1
  have ha₀_le_pi2 : a₀ ≤ π / 2 := arccos_le_pi_div_two.mpr hc₀_pos.le
  have ha₀_le_pi : a₀ ≤ π := by linarith [pi_pos]
  have hcos_a₀ : cos a₀ = D / S := cos_arccos (by linarith) hc₀_lt1.le
  have hsin_a₀ : sin a₀ = (2 * h) / S := by
    rw [show sin a₀ = √(1 - c₀ ^ 2) from sin_arccos c₀]
    have hdiff : 1 - c₀ ^ 2 = ((2 * h) / S) ^ 2 := by
      dsimp only [c₀]
      rw [div_pow, div_pow, sub_eq_iff_eq_add, ← add_div, eq_comm,
        div_eq_one_iff_eq (pow_ne_zero 2 hS_pos.ne')]
      linarith [hS_sq, show (2 * h) ^ 2 = 4 * h ^ 2 by ring]
    rw [hdiff, Real.sqrt_sq (by positivity)]
  let R_wit : ℝ := D * S / (4 * h)
  have hR_wit_pos : 0 < R_wit := by dsimp only [R_wit]; positivity
  let c_wit : Point :=
    (u₀.1 + (D / 2) * e_par.1 - (D ^ 2 / (4 * h)) * e_perp.1,
     u₀.2 + (D / 2) * e_par.2 - (D ^ 2 / (4 * h)) * e_perp.2)
  let A_wit : CircularArc :=
    ⟨c_wit, e_perp, he_perp_unit, R_wit, hR_wit_pos, a₀, ⟨ha₀_pos, ha₀_le_pi⟩⟩
  have h4h_ne : 4 * h ≠ 0 := by positivity
  have hchord_wit : 2 * A_wit.r * sin A_wit.a = D := by
    change 2 * R_wit * sin a₀ = D
    rw [hsin_a₀]
    dsimp only [R_wit]
    calc 2 * (D * S / (4 * h)) * (2 * h / S)
        = D * ((S / S) * ((4 * h) / (4 * h))) := by ring
      _ = D := by rw [div_self hS_pos.ne', div_self h4h_ne, mul_one, mul_one]
  have hfits_wit : Fits (region p) A_wit := by
    intro u hu hb
    change cos a₀ ≤ e_perp.1 * u.1 + e_perp.2 * u.2 at hb
    rw [hcos_a₀] at hb
    let u_ξ : ℝ := e_par.1 * u.1 + e_par.2 * u.2
    let u_η : ℝ := e_perp.1 * u.1 + e_perp.2 * u.2
    have hu_rec := orthonormal_reconstruct he_par_unit he_perp_unit horth u.1 u.2
    have hu1 : u.1 = u_ξ * e_par.1 + u_η * e_perp.1 := by
      dsimp only [u_ξ, u_η]; linarith [hu_rec.1]
    have hu2 : u.2 = u_ξ * e_par.2 + u_η * e_perp.2 := by
      dsimp only [u_ξ, u_η]; linarith [hu_rec.2]
    have hu_frame : u_ξ ^ 2 + u_η ^ 2 = 1 := by
      have hp := orthonormal_parseval he_par_unit he_perp_unit horth u.1 u.2
      have hcomm1 : e_par.1 * u.1 + e_par.2 * u.2 = u.1 * e_par.1 + u.2 * e_par.2 := by ring
      have hcomm2 : e_perp.1 * u.1 + e_perp.2 * u.2 = u.1 * e_perp.1 + u.2 * e_perp.2 := by ring
      dsimp only [u_ξ, u_η]
      rw [hcomm1, hcomm2, hp, hu]
    let ξ : ℝ := D / 2 + R_wit * u_ξ
    let η : ℝ := -(D ^ 2 / (4 * h)) + R_wit * u_η
    have hη0 : 0 ≤ η := by
      have hmul : R_wit * (D / S) ≤ R_wit * u_η :=
        mul_le_mul_of_nonneg_left hb hR_wit_pos.le
      have heval : R_wit * (D / S) = D ^ 2 / (4 * h) := by
        dsimp only [R_wit]
        calc (D * S / (4 * h)) * (D / S) = (D ^ 2 / (4 * h)) * (S / S) := by ring
          _ = D ^ 2 / (4 * h) := by rw [div_self hS_pos.ne', mul_one]
      dsimp only [η]
      linarith
    have hcs1 : D * u_η - 2 * h * u_ξ ≤ S := by
      have hsos : (D * u_η - 2 * h * u_ξ) ^ 2 ≤ S ^ 2 := by
        have hid : (D * u_η - 2 * h * u_ξ) ^ 2 + (2 * h * u_η + D * u_ξ) ^ 2 = S ^ 2 := by
          rw [hS_sq]
          calc (D * u_η - 2 * h * u_ξ) ^ 2 + (2 * h * u_η + D * u_ξ) ^ 2
              = (D ^ 2 + 4 * h ^ 2) * (u_ξ ^ 2 + u_η ^ 2) := by ring
            _ = D ^ 2 + 4 * h ^ 2 := by rw [hu_frame, mul_one]
        linarith [sq_nonneg (2 * h * u_η + D * u_ξ)]
      exact le_of_sq_le_sq_nonneg hS_pos.le hsos
    have hcs2 : D * u_η + 2 * h * u_ξ ≤ S := by
      have hsos : (D * u_η + 2 * h * u_ξ) ^ 2 ≤ S ^ 2 := by
        have hid : (D * u_η + 2 * h * u_ξ) ^ 2 + (2 * h * u_η - D * u_ξ) ^ 2 = S ^ 2 := by
          rw [hS_sq]
          calc (D * u_η + 2 * h * u_ξ) ^ 2 + (2 * h * u_η - D * u_ξ) ^ 2
              = (D ^ 2 + 4 * h ^ 2) * (u_ξ ^ 2 + u_η ^ 2) := by ring
            _ = D ^ 2 + 4 * h ^ 2 := by rw [hu_frame, mul_one]
        linarith [sq_nonneg (2 * h * u_η - D * u_ξ)]
      exact le_of_sq_le_sq_nonneg hS_pos.le hsos
    have hside1 : 0 ≤ 2 * h * ξ - D * η := by
      have hid : (4 * h) * (2 * h * ξ - D * η) = D * S * (S + 2 * h * u_ξ - D * u_η) := by
        dsimp only [ξ, η, R_wit]
        calc (4 * h) * (2 * h * (D / 2 + D * S / (4 * h) * u_ξ) -
              D * (-(D ^ 2 / (4 * h)) + D * S / (4 * h) * u_η))
            = D * (D ^ 2 + 4 * h ^ 2) +
              ((4 * h) * (D * S / (4 * h))) * (2 * h * u_ξ - D * u_η) +
              D * ((4 * h) * (D ^ 2 / (4 * h)) - D ^ 2) := by ring
          _ = D * S ^ 2 + D * S * (2 * h * u_ξ - D * u_η) + D * (D ^ 2 - D ^ 2) := by
              rw [← hS_sq, mul_div_cancel₀ _ h4h_ne, mul_div_cancel₀ _ h4h_ne]
          _ = D * S * (S + 2 * h * u_ξ - D * u_η) := by ring
      have hrhs : 0 ≤ D * S * (S + 2 * h * u_ξ - D * u_η) :=
        mul_nonneg (mul_nonneg hD_pos.le hS_pos.le) (by linarith)
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (by linarith [hh_pos])
    have hside2 : 0 ≤ 2 * h * (D - ξ) - D * η := by
      have hid : (4 * h) * (2 * h * (D - ξ) - D * η) = D * S * (S - 2 * h * u_ξ - D * u_η) := by
        dsimp only [ξ, η, R_wit]
        calc (4 * h) * (2 * h * (D - (D / 2 + D * S / (4 * h) * u_ξ)) -
              D * (-(D ^ 2 / (4 * h)) + D * S / (4 * h) * u_η))
            = D * (D ^ 2 + 4 * h ^ 2) +
              ((4 * h) * (D * S / (4 * h))) * (-2 * h * u_ξ - D * u_η) +
              D * ((4 * h) * (D ^ 2 / (4 * h)) - D ^ 2) := by ring
          _ = D * S ^ 2 + D * S * (-2 * h * u_ξ - D * u_η) + D * (D ^ 2 - D ^ 2) := by
              rw [← hS_sq, mul_div_cancel₀ _ h4h_ne, mul_div_cancel₀ _ h4h_ne]
          _ = D * S * (S - 2 * h * u_ξ - D * u_η) := by ring
      have hrhs : 0 ≤ D * S * (S - 2 * h * u_ξ - D * u_η) :=
        mul_nonneg (mul_nonneg hD_pos.le hS_pos.le) (by linarith)
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (by linarith [hh_pos])
    let c₁ : ℝ := (2 * h * (D - ξ) - D * η) / (2 * h * D)
    let c₂ : ℝ := (2 * h * ξ - D * η) / (2 * h * D)
    let c₃ : ℝ := η / h
    have h2hD_pos : 0 < 2 * h * D := mul_pos (by linarith [hh_pos]) hD_pos
    have hc₁ : 0 ≤ c₁ := div_nonneg hside2 h2hD_pos.le
    have hc₂ : 0 ≤ c₂ := div_nonneg hside1 h2hD_pos.le
    have hc₃ : 0 ≤ c₃ := div_nonneg hη0 hh_pos.le
    have h2hD_ne : 2 * h * D ≠ 0 := h2hD_pos.ne'
    have hcsum : c₁ + c₂ + c₃ = 1 := by
      apply mul_right_cancel₀ h2hD_ne
      dsimp only [c₁, c₂, c₃]
      calc ((2 * h * (D - ξ) - D * η) / (2 * h * D) +
            (2 * h * ξ - D * η) / (2 * h * D) + η / h) * (2 * h * D)
          = ((2 * h * (D - ξ) - D * η) / (2 * h * D)) * (2 * h * D) +
            ((2 * h * ξ - D * η) / (2 * h * D)) * (2 * h * D) +
            ((η / h) * h) * (2 * D) := by ring
        _ = (2 * h * (D - ξ) - D * η) + (2 * h * ξ - D * η) + η * (2 * D) := by
            rw [div_mul_cancel₀ _ h2hD_ne, div_mul_cancel₀ _ h2hD_ne, div_mul_cancel₀ _ hh_pos.ne']
        _ = 1 * (2 * h * D) := by ring
    have hpt : (c_wit.1 + R_wit * u.1, c_wit.2 + R_wit * u.2) =
        (c₁ * u₀.1 + c₂ * v₀.1 + c₃ * p_apex.1,
         c₁ * u₀.2 + c₂ * v₀.2 + c₃ * p_apex.2) := by
      have hv1 : v₀.1 = u₀.1 + D * e_par.1 := by linarith [hvu1]
      have hv2 : v₀.2 = u₀.2 + D * e_par.2 := by linarith [hvu2]
      rw [hp_apex_eq]
      have hlin_c2 : c₂ * D + c₃ * (D / 2) = ξ := by
        apply mul_right_cancel₀ hh_pos.ne'
        dsimp only [c₂, c₃]
        calc ((((2 * h * ξ - D * η) / (2 * h * D)) * D + (η / h) * (D / 2)) * h)
            = (((2 * h * ξ - D * η) / (2 * h * D)) * (2 * h * D)) / 2 +
              ((η / h) * h) * (D / 2) := by ring
          _ = (2 * h * ξ - D * η) / 2 + η * (D / 2) := by
              rw [div_mul_cancel₀ _ h2hD_ne, div_mul_cancel₀ _ hh_pos.ne']
          _ = ξ * h := by ring
      have hlin_c3 : c₃ * h = η := div_mul_cancel₀ η hh_pos.ne'
      apply Prod.ext
      · calc c_wit.1 + R_wit * u.1
            = u₀.1 + ξ * e_par.1 + η * e_perp.1 := by
                dsimp only [c_wit, ξ, η]; rw [hu1]; ring
          _ = (c₁ + c₂ + c₃) * u₀.1 + (c₂ * D + c₃ * (D / 2)) * e_par.1 +
              (c₃ * h) * e_perp.1 := by rw [hcsum, hlin_c2, hlin_c3]; ring
          _ = c₁ * u₀.1 + c₂ * v₀.1 + c₃ * (u₀.1 + (D / 2) * e_par.1 + h * e_perp.1) := by
              rw [hv1]; ring
      · calc c_wit.2 + R_wit * u.2
            = u₀.2 + ξ * e_par.2 + η * e_perp.2 := by
                dsimp only [c_wit, ξ, η]; rw [hu2]; ring
          _ = (c₁ + c₂ + c₃) * u₀.2 + (c₂ * D + c₃ * (D / 2)) * e_par.2 +
              (c₃ * h) * e_perp.2 := by rw [hcsum, hlin_c2, hlin_c3]; ring
          _ = c₁ * u₀.2 + c₂ * v₀.2 + c₃ * (u₀.2 + (D / 2) * e_par.2 + h * e_perp.2) := by
              rw [hv2]; ring
    change region p (c_wit.1 + R_wit * u.1, c_wit.2 + R_wit * u.2)
    rw [hpt]
    exact region_combo3 p hu₀ hv₀ hp_apex hc₁ hc₂ hc₃ hcsum
  exact ⟨A_wit, hfits_wit, ha₀_le_pi2, hchord_wit⟩

private lemma exists_diameter_and_witness {n : ℕ} (p : Fin n → Halfplane)
    (hSB : SolidBounded (region p)) :
    ∃ (R₀ D : ℝ) (A_wit : CircularArc),
      0 < R₀ ∧
      (∀ x : Point, region p x → x.1 ^ 2 + x.2 ^ 2 ≤ R₀ ^ 2) ∧
      0 < D ∧
      (∀ x y : Point, region p x → region p y →
        (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ D ^ 2) ∧
      Fits (region p) A_wit ∧
      A_wit.a ≤ π / 2 ∧
      2 * A_wit.r * sin A_wit.a = D := by
  obtain ⟨⟨z, ρ, hρ, hball⟩, ⟨R, hbound⟩⟩ := hSB
  let R₀ : ℝ := |R| + 1
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀_bd : ∀ x : Point, region p x → x.1 ^ 2 + x.2 ^ 2 ≤ R₀ ^ 2 := by
    intro x hx
    have h1 := hbound x hx
    have h2 : R ^ 2 ≤ R₀ ^ 2 := by
      dsimp only [R₀]
      have habs : |R| ^ 2 = R ^ 2 := sq_abs R
      have hnn : 0 ≤ |R| := abs_nonneg R
      linarith [show (|R| + 1) ^ 2 = |R| ^ 2 + 2 * |R| + 1 by ring]
    linarith
  let K : Set Point := {x : Point | region p x}
  have hK_closed : IsClosed K := region_isClosed p
  let Box : Set Point := Set.Icc (-R₀) R₀ ×ˢ Set.Icc (-R₀) R₀
  have hBox_compact : IsCompact Box := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Box := by
    intro x hx
    have hbd := hR₀_bd x hx
    exact ⟨abs_le.mp (abs_le_of_sq_add_sq_le hR₀_pos.le hbd),
           abs_le.mp (abs_snd_le_of_sq_add_sq_le hR₀_pos.le hbd)⟩
  have hK_compact : IsCompact K := hBox_compact.of_isClosed_subset hK_closed hK_sub
  have hz_mem : z ∈ K := hball z (by simp; positivity)
  have hKK_compact : IsCompact (K ×ˢ K) := hK_compact.prod hK_compact
  have hKK_ne : (K ×ˢ K).Nonempty := ⟨(z, z), hz_mem, hz_mem⟩
  let d_sq : Point × Point → ℝ := fun q => (q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2
  have hd_cont : Continuous d_sq := by dsimp only [d_sq]; fun_prop
  obtain ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, hmax⟩ :=
    hKK_compact.exists_isMaxOn hKK_ne hd_cont.continuousOn
  rw [isMaxOn_iff] at hmax
  let D : ℝ := √(d_sq (u₀, v₀))
  have hD_sq : D ^ 2 = (u₀.1 - v₀.1) ^ 2 + (u₀.2 - v₀.2) ^ 2 :=
    Real.sq_sqrt (by dsimp only [d_sq]; positivity)
  have hD_diam : ∀ x y : Point, region p x → region p y →
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ D ^ 2 := by
    intro x y hx hy
    rw [hD_sq]
    exact hmax (x, y) ⟨hx, hy⟩
  have hD_pos : 0 < D := by
    let x₁ : Point := (z.1 - ρ / 3, z.2)
    let x₂ : Point := (z.1 + ρ / 3, z.2)
    have hρ_sq : (ρ / 3) ^ 2 < ρ ^ 2 := by
      have : ρ ^ 2 - (ρ / 3) ^ 2 = (8 / 9) * ρ ^ 2 := by ring
      linarith [sq_pos_of_pos hρ]
    have hx₁ : region p x₁ := hball x₁ (by dsimp only [x₁]; linarith)
    have hx₂ : region p x₂ := hball x₂ (by dsimp only [x₂]; linarith)
    have hle := hD_diam x₁ x₂ hx₁ hx₂
    have hdiff : (x₁.1 - x₂.1) ^ 2 + (x₁.2 - x₂.2) ^ 2 = (2 * ρ / 3) ^ 2 := by
      dsimp only [x₁, x₂]; ring
    rw [hdiff] at hle
    have hle_lin : 2 * ρ / 3 ≤ D := le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) hle
    linarith
  let e_par : Point := ((v₀.1 - u₀.1) / D, (v₀.2 - u₀.2) / D)
  have he_par_unit : e_par.1 ^ 2 + e_par.2 ^ 2 = 1 := by
    dsimp only [e_par]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD_pos.ne')]
    linarith [hD_sq, show (v₀.1 - u₀.1) ^ 2 + (v₀.2 - u₀.2) ^ 2 =
      (u₀.1 - v₀.1) ^ 2 + (u₀.2 - v₀.2) ^ 2 by ring]
  have hvu1 : v₀.1 - u₀.1 = D * e_par.1 := by
    dsimp only [e_par]; exact (mul_div_cancel₀ _ hD_pos.ne').symm
  have hvu2 : v₀.2 - u₀.2 = D * e_par.2 := by
    dsimp only [e_par]; exact (mul_div_cancel₀ _ hD_pos.ne').symm
  let n₀ : Point := (-e_par.2, e_par.1)
  let η_z : ℝ := (z.1 - u₀.1) * n₀.1 + (z.2 - u₀.2) * n₀.2
  let e_perp : Point := if 0 ≤ η_z then n₀ else (-n₀.1, -n₀.2)
  have he_perp_unit : e_perp.1 ^ 2 + e_perp.2 ^ 2 = 1 := by
    dsimp only [e_perp, n₀]
    split_ifs <;> linear_combination he_par_unit
  have horth : e_par.1 * e_perp.1 + e_par.2 * e_perp.2 = 0 := by
    dsimp only [e_perp, n₀]
    split_ifs <;> ring
  have hη_z_nonneg : 0 ≤ (z.1 - u₀.1) * e_perp.1 + (z.2 - u₀.2) * e_perp.2 := by
    dsimp only [e_perp]
    split_ifs with hsign
    · exact hsign
    · change 0 ≤ (z.1 - u₀.1) * (-n₀.1) + (z.2 - u₀.2) * (-n₀.2)
      have : (z.1 - u₀.1) * (-n₀.1) + (z.2 - u₀.2) * (-n₀.2) = -η_z := by
        dsimp only [η_z]; ring
      linarith
  let ρ₀ : ℝ := ρ / 2
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  let w : Point := (z.1 + ρ₀ * e_perp.1, z.2 + ρ₀ * e_perp.2)
  have hw_mem : region p w := by
    apply hball w
    have hdist : (w.1 - z.1) ^ 2 + (w.2 - z.2) ^ 2 = ρ₀ ^ 2 := by
      dsimp only [w]
      linear_combination ρ₀ ^ 2 * he_perp_unit
    rw [hdist]
    dsimp only [ρ₀]
    have : ρ ^ 2 - (ρ / 2) ^ 2 = (3 / 4) * ρ ^ 2 := by ring
    linarith [sq_pos_of_pos hρ]
  let ξ_w : ℝ := (w.1 - u₀.1) * e_par.1 + (w.2 - u₀.2) * e_par.2
  let η_w : ℝ := (w.1 - u₀.1) * e_perp.1 + (w.2 - u₀.2) * e_perp.2
  have hη_w_pos : 0 < η_w := by
    have hexp : η_w = ((z.1 - u₀.1) * e_perp.1 + (z.2 - u₀.2) * e_perp.2) +
        ρ₀ * (e_perp.1 ^ 2 + e_perp.2 ^ 2) := by
      dsimp only [η_w, w]; ring
    rw [hexp, he_perp_unit, mul_one]
    linarith
  have hwu₀ : ξ_w ^ 2 + η_w ^ 2 ≤ D ^ 2 := by
    dsimp only [ξ_w, η_w]
    rw [orthonormal_parseval he_par_unit he_perp_unit horth]
    exact hD_diam w u₀ hw_mem hu₀
  have hwv₀ : (ξ_w - D) ^ 2 + η_w ^ 2 ≤ D ^ 2 := by
    have h1 : (w.1 - v₀.1) * e_par.1 + (w.2 - v₀.2) * e_par.2 = ξ_w - D := by
      dsimp only [ξ_w]
      linear_combination -e_par.1 * hvu1 - e_par.2 * hvu2 - D * he_par_unit
    have h2 : (w.1 - v₀.1) * e_perp.1 + (w.2 - v₀.2) * e_perp.2 = η_w := by
      dsimp only [η_w]
      linear_combination -e_perp.1 * hvu1 - e_perp.2 * hvu2 - D * horth
    rw [← h1, ← h2, orthonormal_parseval he_par_unit he_perp_unit horth]
    exact hD_diam w v₀ hw_mem hv₀
  have hξ_pos : 0 < ξ_w := by
    have h2d : 0 < 2 * D * ξ_w := by
      have hexp : (ξ_w - D) ^ 2 = ξ_w ^ 2 - 2 * D * ξ_w + D ^ 2 := by ring
      linarith [hwv₀, sq_nonneg ξ_w, sq_pos_of_pos hη_w_pos]
    exact pos_of_mul_pos_right h2d (by positivity)
  have hξ_lt_D : ξ_w < D :=
    lt_of_sq_lt_sq_nonneg hD_pos.le (by linarith [hwu₀, sq_pos_of_pos hη_w_pos])
  let q_base : Point :=
    ((ξ_w / D) * u₀.1 + ((D - ξ_w) / D) * v₀.1,
     (ξ_w / D) * u₀.2 + ((D - ξ_w) / D) * v₀.2)
  have hq_base : region p q_base := by
    refine region_combo2 p hu₀ hv₀ (div_nonneg hξ_pos.le hD_pos.le)
      (div_nonneg (by linarith) hD_pos.le) ?_
    rw [← add_div, add_sub_cancel, div_self hD_pos.ne']
  let p_apex : Point := ((1 / 2) * w.1 + (1 / 2) * q_base.1, (1 / 2) * w.2 + (1 / 2) * q_base.2)
  have hp_apex : region p p_apex :=
    region_combo2 p hw_mem hq_base (by norm_num) (by norm_num) (by norm_num)
  let h : ℝ := η_w / 2
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hp_apex_eq :
      p_apex = (u₀.1 + (D / 2) * e_par.1 + h * e_perp.1,
                u₀.2 + (D / 2) * e_par.2 + h * e_perp.2) := by
    have hw_rec := orthonormal_reconstruct he_par_unit he_perp_unit horth
      (w.1 - u₀.1) (w.2 - u₀.2)
    have hw1 : w.1 = u₀.1 + ξ_w * e_par.1 + η_w * e_perp.1 := by
      dsimp only [ξ_w, η_w]; linarith [hw_rec.1]
    have hw2 : w.2 = u₀.2 + ξ_w * e_par.2 + η_w * e_perp.2 := by
      dsimp only [ξ_w, η_w]; linarith [hw_rec.2]
    have hq1 : q_base.1 = u₀.1 + (D - ξ_w) * e_par.1 := by
      dsimp only [q_base]
      have hv1 : v₀.1 = u₀.1 + D * e_par.1 := by linarith [hvu1]
      rw [hv1]
      calc (ξ_w / D) * u₀.1 + ((D - ξ_w) / D) * (u₀.1 + D * e_par.1)
          = ((ξ_w + (D - ξ_w)) / D) * u₀.1 + (((D - ξ_w) / D) * D) * e_par.1 := by ring
        _ = u₀.1 + (D - ξ_w) * e_par.1 := by
            rw [add_sub_cancel, div_self hD_pos.ne', one_mul, div_mul_cancel₀ _ hD_pos.ne']
    have hq2 : q_base.2 = u₀.2 + (D - ξ_w) * e_par.2 := by
      dsimp only [q_base]
      have hv2 : v₀.2 = u₀.2 + D * e_par.2 := by linarith [hvu2]
      rw [hv2]
      calc (ξ_w / D) * u₀.2 + ((D - ξ_w) / D) * (u₀.2 + D * e_par.2)
          = ((ξ_w + (D - ξ_w)) / D) * u₀.2 + (((D - ξ_w) / D) * D) * e_par.2 := by ring
        _ = u₀.2 + (D - ξ_w) * e_par.2 := by
            rw [add_sub_cancel, div_self hD_pos.ne', one_mul, div_mul_cancel₀ _ hD_pos.ne']
    apply Prod.ext
    · dsimp only [p_apex, h]; rw [hw1, hq1]; ring
    · dsimp only [p_apex, h]; rw [hw2, hq2]; ring
  obtain ⟨A_wit, hfits_wit, ha₀_le_pi2, hchord_wit⟩ :=
    isosceles_arc_witness p hu₀ hv₀ hp_apex hD_pos hh_pos
      he_par_unit he_perp_unit horth hvu1 hvu2 hp_apex_eq
  exact ⟨R₀, D, A_wit, hR₀_pos, hR₀_bd, hD_pos, hD_diam, hfits_wit, ha₀_le_pi2, hchord_wit⟩

private lemma arc_chord_le_diam {n : ℕ} (p : Fin n → Halfplane) {D : ℝ} (hD_pos : 0 < D)
    (hD_diam : ∀ x y : Point, region p x → region p y →
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ D ^ 2)
    (B : CircularArc) (hB : Fits (region p) B) :
    2 * B.r * sin B.a ≤ D := by
  let u_pos : Point := (cos B.a * B.middle.1 - sin B.a * B.middle.2,
                        cos B.a * B.middle.2 + sin B.a * B.middle.1)
  let u_neg : Point := (cos B.a * B.middle.1 + sin B.a * B.middle.2,
                        cos B.a * B.middle.2 - sin B.a * B.middle.1)
  have hu_pos : u_pos.1 ^ 2 + u_pos.2 ^ 2 = 1 := by
    calc u_pos.1 ^ 2 + u_pos.2 ^ 2
        = (cos B.a ^ 2 + sin B.a ^ 2) * (B.middle.1 ^ 2 + B.middle.2 ^ 2) := by
            dsimp only [u_pos]; ring
      _ = 1 := by rw [cos_sq_add_sin_sq, B.unit, mul_one]
  have hu_neg : u_neg.1 ^ 2 + u_neg.2 ^ 2 = 1 := by
    calc u_neg.1 ^ 2 + u_neg.2 ^ 2
        = (cos B.a ^ 2 + sin B.a ^ 2) * (B.middle.1 ^ 2 + B.middle.2 ^ 2) := by
            dsimp only [u_neg]; ring
      _ = 1 := by rw [cos_sq_add_sin_sq, B.unit, mul_one]
  have hd_pos : cos B.a ≤ B.middle.1 * u_pos.1 + B.middle.2 * u_pos.2 := by
    have : B.middle.1 * u_pos.1 + B.middle.2 * u_pos.2 = cos B.a := by
      dsimp only [u_pos]; linear_combination cos B.a * B.unit
    linarith
  have hd_neg : cos B.a ≤ B.middle.1 * u_neg.1 + B.middle.2 * u_neg.2 := by
    have : B.middle.1 * u_neg.1 + B.middle.2 * u_neg.2 = cos B.a := by
      dsimp only [u_neg]; linear_combination cos B.a * B.unit
    linarith
  have hp_pos := hB u_pos hu_pos hd_pos
  have hp_neg := hB u_neg hu_neg hd_neg
  have hsq := hD_diam _ _ hp_pos hp_neg
  have hdiff : ((B.center.1 + B.r * u_pos.1) - (B.center.1 + B.r * u_neg.1)) ^ 2 +
      ((B.center.2 + B.r * u_pos.2) - (B.center.2 + B.r * u_neg.2)) ^ 2 =
      (2 * B.r * sin B.a) ^ 2 := by
    dsimp only [u_pos, u_neg]
    linear_combination (2 * B.r * sin B.a) ^ 2 * B.unit
  rw [hdiff] at hsq
  exact le_of_sq_le_sq_nonneg hD_pos.le hsq

private lemma exists_arc_maximizing {n : ℕ} (p : Fin n → Halfplane)
    {R₀ D : ℝ} (hR₀_pos : 0 < R₀)
    (hR₀_bd : ∀ x : Point, region p x → x.1 ^ 2 + x.2 ^ 2 ≤ R₀ ^ 2)
    (hD_pos : 0 < D)
    (hD_diam : ∀ x y : Point, region p x → region p y →
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ D ^ 2)
    (f_raw : ℝ → ℝ → ℝ)
    (hf_cont : Continuous (fun q : ℝ × ℝ => f_raw q.1 q.2))
    (hf_le_len : ∀ B : CircularArc, f_raw B.r B.a ≤ 2 * B.r * B.a)
    (A₀ : CircularArc) (hA₀ : Fits (region p) A₀)
    (hgt : D < f_raw A₀.r A₀.a) :
    ∃ A : CircularArc, Fits (region p) A ∧
      ∀ B : CircularArc, Fits (region p) B → f_raw B.r B.a ≤ f_raw A.r A.a := by
  let L₀ : ℝ := f_raw A₀.r A₀.a
  have hL₀_gt_D : D < L₀ := hgt
  have hL₀_pos : 0 < L₀ := lt_trans hD_pos hL₀_gt_D
  let ε₀ : ℝ := L₀ - D
  have hε₀_pos : 0 < ε₀ := sub_pos.mpr hL₀_gt_D
  let a_min : ℝ := min 1 (√(3 * ε₀ / (D + ε₀)))
  have ha_min_pos : 0 < a_min := by
    dsimp only [a_min]
    refine lt_min (by norm_num) (Real.sqrt_pos.mpr ?_)
    positivity
  have ha_min_sq : a_min ^ 2 ≤ 3 * ε₀ / (D + ε₀) := by
    have hle : a_min ≤ √(3 * ε₀ / (D + ε₀)) := min_le_right _ _
    have h1 : a_min ^ 2 ≤ (√(3 * ε₀ / (D + ε₀))) ^ 2 :=
      mul_self_le_mul_self ha_min_pos.le hle |> fun h => by simpa [sq] using h
    rwa [Real.sq_sqrt (by positivity)] at h1
  have ha_min_le1 : a_min ≤ 1 := min_le_left _ _
  have hsin_amin_pos : 0 < sin a_min :=
    sin_pos_of_pos_of_lt_pi ha_min_pos (by linarith [pi_gt_three])
  have hsin_amin_le1 : sin a_min ≤ 1 := sin_le_one a_min
  let r_min : ℝ := L₀ / (2 * π)
  have hr_min_pos : 0 < r_min := div_pos hL₀_pos (by positivity)
  let R_max : ℝ := D / (2 * sin a_min)
  have hR_max_pos : 0 < R_max := div_pos hD_pos (by positivity)
  let C_max : ℝ := R₀ + R_max
  have h_bounds : ∀ B : CircularArc, Fits (region p) B → L₀ ≤ 2 * B.r * B.a →
      r_min ≤ B.r ∧ B.r ≤ R_max ∧ a_min ≤ B.a ∧ B.a ≤ π ∧
      |B.center.1| ≤ C_max ∧ |B.center.2| ≤ C_max := by
    intro B hB hlen
    have hr_lo : r_min ≤ B.r := by
      dsimp only [r_min]
      rw [div_le_iff₀ (by positivity)]
      have hle_pi : 2 * B.r * B.a ≤ B.r * (2 * π) := by
        calc 2 * B.r * B.a = (2 * B.r) * B.a := by ring
          _ ≤ (2 * B.r) * π := mul_le_mul_of_nonneg_left B.angle.2 (by linarith [B.pos])
          _ = B.r * (2 * π) := by ring
      linarith
    have ha_lo : a_min ≤ B.a := by
      by_contra hlt
      push Not at hlt
      have hBa_pos : 0 < B.a := B.angle.1
      have hBa_sq_lt : B.a ^ 2 < a_min ^ 2 := by
        have := mul_lt_mul'' hlt hlt hBa_pos.le hBa_pos.le
        simpa [sq] using this
      have hBa_sq_le : B.a ^ 2 < 3 * ε₀ / (D + ε₀) := lt_of_lt_of_le hBa_sq_lt ha_min_sq
      have hcube : B.a * (1 - B.a ^ 2 / 6) ≤ sin B.a := by
        have h := sin_ge_sub_cube hBa_pos.le
        linarith [show B.a * (1 - B.a ^ 2 / 6) = B.a - B.a ^ 3 / 6 by ring]
      have hcoeff : 1 - (3 * ε₀ / (D + ε₀)) / 6 < 1 - B.a ^ 2 / 6 := by linarith
      have hDe_ne : D + ε₀ ≠ 0 := by positivity
      have h2De_ne : 2 * (D + ε₀) ≠ 0 := by positivity
      have hcoeff_eq : 1 - (3 * ε₀ / (D + ε₀)) / 6 = (2 * D + ε₀) / (2 * (D + ε₀)) := by
        rw [eq_div_iff h2De_ne]
        calc (1 - (3 * ε₀ / (D + ε₀)) / 6) * (2 * (D + ε₀))
            = 2 * (D + ε₀) - ((3 * ε₀ / (D + ε₀)) * (D + ε₀)) / 3 := by ring
          _ = 2 * (D + ε₀) - (3 * ε₀) / 3 := by rw [div_mul_cancel₀ _ hDe_ne]
          _ = 2 * D + ε₀ := by ring
      have hcoeff_pos : 0 < (2 * D + ε₀) / (2 * (D + ε₀)) := by positivity
      have hsin_gt : B.a * ((2 * D + ε₀) / (2 * (D + ε₀))) < sin B.a := by
        have h1 : B.a * ((2 * D + ε₀) / (2 * (D + ε₀))) < B.a * (1 - B.a ^ 2 / 6) := by
          rw [← hcoeff_eq]
          exact mul_lt_mul_of_pos_left hcoeff hBa_pos
        linarith
      have hchord := arc_chord_le_diam p hD_pos hD_diam B hB
      have hprod1 : (D + ε₀) * ((2 * D + ε₀) / (2 * (D + ε₀))) ≤
          (2 * B.r * B.a) * ((2 * D + ε₀) / (2 * (D + ε₀))) :=
        mul_le_mul_of_nonneg_right (by dsimp only [ε₀]; linarith) hcoeff_pos.le
      have hprod2 : (2 * B.r * B.a) * ((2 * D + ε₀) / (2 * (D + ε₀))) <
          2 * B.r * sin B.a := by
        calc (2 * B.r * B.a) * ((2 * D + ε₀) / (2 * (D + ε₀)))
            = 2 * B.r * (B.a * ((2 * D + ε₀) / (2 * (D + ε₀)))) := by ring
          _ < 2 * B.r * sin B.a := mul_lt_mul_of_pos_left hsin_gt (by linarith [B.pos])
      have hlhs_val : (D + ε₀) * ((2 * D + ε₀) / (2 * (D + ε₀))) = D + ε₀ / 2 := by
        calc (D + ε₀) * ((2 * D + ε₀) / (2 * (D + ε₀)))
            = (((2 * D + ε₀) / (2 * (D + ε₀))) * (2 * (D + ε₀))) / 2 := by ring
          _ = (2 * D + ε₀) / 2 := by rw [div_mul_cancel₀ _ h2De_ne]
          _ = D + ε₀ / 2 := by ring
      linarith
    have hr_hi : B.r ≤ R_max := by
      by_cases hpi2 : B.a ≤ π / 2
      · have hsin_le : sin a_min ≤ sin B.a :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hpi2 ha_lo
        have hchord := arc_chord_le_diam p hD_pos hD_diam B hB
        have h1 : 2 * B.r * sin a_min ≤ D := by
          calc 2 * B.r * sin a_min
              ≤ 2 * B.r * sin B.a := mul_le_mul_of_nonneg_left hsin_le (by linarith [B.pos])
            _ ≤ D := hchord
        dsimp only [R_max]
        rw [le_div_iff₀ (by positivity)]
        linarith
      · push Not at hpi2
        have hcos_le0 : cos B.a ≤ 0 := by
          rw [← cos_pi_div_two]
          exact cos_le_cos_of_nonneg_of_le_pi (by positivity) B.angle.2 hpi2.le
        let uL : Point := (-B.middle.2, B.middle.1)
        let uR : Point := (B.middle.2, -B.middle.1)
        have huL : uL.1 ^ 2 + uL.2 ^ 2 = 1 := by dsimp only [uL]; linear_combination B.unit
        have huR : uR.1 ^ 2 + uR.2 ^ 2 = 1 := by dsimp only [uR]; linear_combination B.unit
        have hdL : cos B.a ≤ B.middle.1 * uL.1 + B.middle.2 * uL.2 := by
          have : B.middle.1 * uL.1 + B.middle.2 * uL.2 = 0 := by dsimp only [uL]; ring
          linarith
        have hdR : cos B.a ≤ B.middle.1 * uR.1 + B.middle.2 * uR.2 := by
          have : B.middle.1 * uR.1 + B.middle.2 * uR.2 = 0 := by dsimp only [uR]; ring
          linarith
        have hpL := hB uL huL hdL
        have hpR := hB uR huR hdR
        have hsq := hD_diam _ _ hpL hpR
        have hdiff : ((B.center.1 + B.r * uL.1) - (B.center.1 + B.r * uR.1)) ^ 2 +
            ((B.center.2 + B.r * uL.2) - (B.center.2 + B.r * uR.2)) ^ 2 =
            (2 * B.r) ^ 2 := by
          dsimp only [uL, uR]
          linear_combination (2 * B.r) ^ 2 * B.unit
        rw [hdiff] at hsq
        have h2r : 2 * B.r ≤ D := le_of_sq_le_sq_nonneg hD_pos.le hsq
        dsimp only [R_max]
        rw [le_div_iff₀ (by positivity)]
        calc B.r * (2 * sin a_min) = (2 * B.r) * sin a_min := by ring
          _ ≤ (2 * B.r) * 1 := mul_le_mul_of_nonneg_left hsin_amin_le1 (by linarith [B.pos])
          _ ≤ D := by linarith
    have hmid : region p (B.center.1 + B.r * B.middle.1, B.center.2 + B.r * B.middle.2) := by
      refine hB B.middle B.unit ?_
      rw [show B.middle.1 * B.middle.1 + B.middle.2 * B.middle.2 =
          B.middle.1 ^ 2 + B.middle.2 ^ 2 by ring, B.unit]
      exact cos_le_one B.a
    have hmid_bd := hR₀_bd _ hmid
    have hm1 : |B.center.1 + B.r * B.middle.1| ≤ R₀ :=
      abs_le_of_sq_add_sq_le hR₀_pos.le hmid_bd
    have hm2 : |B.center.2 + B.r * B.middle.2| ≤ R₀ :=
      abs_snd_le_of_sq_add_sq_le hR₀_pos.le hmid_bd
    have he1 : |B.middle.1| ≤ 1 :=
      abs_le_of_sq_add_sq_le (by norm_num) (by rw [B.unit]; norm_num)
    have he2 : |B.middle.2| ≤ 1 :=
      abs_snd_le_of_sq_add_sq_le (by norm_num) (by rw [B.unit]; norm_num)
    have hc1 : |B.center.1| ≤ C_max := center_abs_le B.pos.le hr_hi hm1 he1
    have hc2 : |B.center.2| ≤ C_max := center_abs_le B.pos.le hr_hi hm2 he2
    exact ⟨hr_lo, hr_hi, ha_lo, B.angle.2, hc1, hc2⟩
  let Param := Point × Point × ℝ × ℝ
  let BoxP : Set Param :=
    (Set.Icc (-C_max) C_max ×ˢ Set.Icc (-C_max) C_max) ×ˢ
    ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ
     (Set.Icc r_min R_max ×ˢ Set.Icc a_min π))
  have hBoxP_compact : IsCompact BoxP :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_Icc.prod isCompact_Icc))
  let Ω : Set Param :=
    (BoxP ∩ {q : Param | q.2.1.1 ^ 2 + q.2.1.2 ^ 2 = 1}) ∩
    ⋂ τ : Set.Icc (-1 : ℝ) 1, ⋂ i : Fin n,
      {q : Param |
        (p i).1 * (q.1.1 + q.2.2.1 *
          (cos ((τ : ℝ) * q.2.2.2) * q.2.1.1 - sin ((τ : ℝ) * q.2.2.2) * q.2.1.2)) +
        (p i).2.1 * (q.1.2 + q.2.2.1 *
          (cos ((τ : ℝ) * q.2.2.2) * q.2.1.2 + sin ((τ : ℝ) * q.2.2.2) * q.2.1.1)) ≤
        (p i).2.2}
  have hΩ_closed : IsClosed Ω := by
    refine (hBoxP_compact.isClosed.inter ?_).inter ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine isClosed_iInter fun τ => isClosed_iInter fun i => isClosed_le ?_ continuous_const
      fun_prop
  have hΩ_sub : Ω ⊆ BoxP := fun _ hq => hq.1.1
  have hΩ_compact : IsCompact Ω := hBoxP_compact.of_isClosed_subset hΩ_closed hΩ_sub
  have arc_mem_Ω : ∀ B : CircularArc, Fits (region p) B → L₀ ≤ 2 * B.r * B.a →
      (B.center, B.middle, B.r, B.a) ∈ Ω := by
    intro B hB hlen
    obtain ⟨hr_lo, hr_hi, ha_lo, ha_hi, hc1, hc2⟩ := h_bounds B hB hlen
    have he1 : B.middle.1 ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (abs_le_of_sq_add_sq_le (by norm_num) (by rw [B.unit]; norm_num))
    have he2 : B.middle.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (abs_snd_le_of_sq_add_sq_le (by norm_num) (by rw [B.unit]; norm_num))
    have hbox : (B.center, B.middle, B.r, B.a) ∈ BoxP :=
      ⟨⟨abs_le.mp hc1, abs_le.mp hc2⟩, ⟨he1, he2⟩, ⟨hr_lo, hr_hi⟩, ⟨ha_lo, ha_hi⟩⟩
    have hparam := (capFits_cos_iff_param (region p) B.center B.middle B.unit
      B.r B.a B.angle.1 B.angle.2).mp hB
    refine ⟨⟨hbox, B.unit⟩, ?_⟩
    rw [Set.mem_iInter]
    intro τ
    rw [Set.mem_iInter]
    intro i
    exact hparam τ.val τ.property i
  have hA₀_len : L₀ ≤ 2 * A₀.r * A₀.a := hf_le_len A₀
  have hA₀_mem : (A₀.center, A₀.middle, A₀.r, A₀.a) ∈ Ω := arc_mem_Ω A₀ hA₀ hA₀_len
  have hΩ_ne : Ω.Nonempty := ⟨_, hA₀_mem⟩
  let obj : Param → ℝ := fun q => f_raw q.2.2.1 q.2.2.2
  have hobj_cont : Continuous obj :=
    hf_cont.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  obtain ⟨q_max, hq_mem, hq_max⟩ := hΩ_compact.exists_isMaxOn hΩ_ne hobj_cont.continuousOn
  rw [isMaxOn_iff] at hq_max
  obtain ⟨⟨⟨_, _, ⟨hr_lo, _⟩, ⟨ha_lo, ha_hi⟩⟩, hunit_max⟩, hparam_max⟩ := hq_mem
  let A_max : CircularArc :=
    ⟨q_max.1, q_max.2.1, hunit_max, q_max.2.2.1, lt_of_lt_of_le hr_min_pos hr_lo,
     q_max.2.2.2, ⟨lt_of_lt_of_le ha_min_pos ha_lo, ha_hi⟩⟩
  have hA_max_fits : Fits (region p) A_max := by
    refine (capFits_cos_iff_param (region p) q_max.1 q_max.2.1 hunit_max q_max.2.2.1 q_max.2.2.2
      (lt_of_lt_of_le ha_min_pos ha_lo) ha_hi).mpr fun τ hτ i => ?_
    have h1 := Set.mem_iInter.mp hparam_max ⟨τ, hτ⟩
    exact Set.mem_iInter.mp h1 i
  have hL₀_le_max : L₀ ≤ f_raw A_max.r A_max.a := hq_max _ hA₀_mem
  refine ⟨A_max, hA_max_fits, ?_⟩
  intro B hB
  by_cases hB_hi : L₀ ≤ f_raw B.r B.a
  · have hB_len : L₀ ≤ 2 * B.r * B.a := le_trans hB_hi (hf_le_len B)
    exact hq_max _ (arc_mem_Ω B hB hB_len)
  · push Not at hB_hi
    exact le_trans hB_hi.le hL₀_le_max

theorem h1_proof :
    ∀ (n : ℕ) (p : Fin n → Halfplane), SolidBounded (region p) →
      (∃ A, Longest (region p) A) ∧ ∀ m : ℕ, 2 ≤ m →
        ∃ B, admissible (region p) m B ∧
          ∀ C, admissible (region p) m C → score m C ≤ score m B := by
  intro n p hSB
  obtain ⟨R₀, D, A_wit, hR₀_pos, hR₀_bd, hD_pos, hD_diam, hfits_wit, ha_le_pi2, hchord_wit⟩ :=
    exists_diameter_and_witness p hSB
  constructor
  · have hgt_len : D < 2 * A_wit.r * A_wit.a := by
      have h2_pos : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
      have h2 := sin_mul_lt_mul_sin 2 (le_refl 2)
        (div_pos A_wit.angle.1 h2_pos)
        (by rw [mul_div_cancel₀ _ h2_pos.ne']; exact ha_le_pi2)
      rw [mul_div_cancel₀ _ h2_pos.ne'] at h2
      have hsin_le : sin (A_wit.a / ((2 : ℕ) : ℝ)) ≤ A_wit.a / ((2 : ℕ) : ℝ) :=
        sin_le (div_nonneg A_wit.angle.1.le h2_pos.le)
      push_cast at h2 hsin_le
      have h1 : sin A_wit.a < A_wit.a := lt_of_lt_of_le h2 (by linarith)
      calc D = (2 * A_wit.r) * sin A_wit.a := by linarith [hchord_wit]
        _ < (2 * A_wit.r) * A_wit.a := mul_lt_mul_of_pos_left h1 (by linarith [A_wit.pos])
    obtain ⟨A, hA_fits, hA_max⟩ :=
      exists_arc_maximizing p hR₀_pos hR₀_bd hD_pos hD_diam
        (fun r a => 2 * r * a) (by fun_prop) (fun _ => le_refl _)
        A_wit hfits_wit hgt_len
    exact ⟨A, hA_fits, hA_max⟩
  · intro m hm
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hgt_m : D < 2 * (m : ℝ) * A_wit.r * sin (A_wit.a / (m : ℝ)) := by
      have hm_lt := sin_mul_lt_mul_sin m hm (div_pos A_wit.angle.1 hm_pos)
        (by rw [mul_div_cancel₀ _ hm_pos.ne']; exact ha_le_pi2)
      rw [mul_div_cancel₀ _ hm_pos.ne'] at hm_lt
      calc D = (2 * A_wit.r) * sin A_wit.a := by linarith [hchord_wit]
        _ < (2 * A_wit.r) * ((m : ℝ) * sin (A_wit.a / (m : ℝ))) :=
            mul_lt_mul_of_pos_left hm_lt (by linarith [A_wit.pos])
        _ = 2 * (m : ℝ) * A_wit.r * sin (A_wit.a / (m : ℝ)) := by ring
    have hle_len_m : ∀ B : CircularArc,
        2 * (m : ℝ) * B.r * sin (B.a / (m : ℝ)) ≤ 2 * B.r * B.a := by
      intro B
      have hsin : sin (B.a / (m : ℝ)) ≤ B.a / (m : ℝ) :=
        sin_le (div_nonneg B.angle.1.le hm_pos.le)
      have hmul : (m : ℝ) * sin (B.a / (m : ℝ)) ≤ B.a := by
        calc (m : ℝ) * sin (B.a / (m : ℝ))
            ≤ (m : ℝ) * (B.a / (m : ℝ)) := mul_le_mul_of_nonneg_left hsin hm_pos.le
          _ = B.a := mul_div_cancel₀ B.a hm_pos.ne'
      calc 2 * (m : ℝ) * B.r * sin (B.a / (m : ℝ))
          = (2 * B.r) * ((m : ℝ) * sin (B.a / (m : ℝ))) := by ring
        _ ≤ (2 * B.r) * B.a := mul_le_mul_of_nonneg_left hmul (by linarith [B.pos])
    obtain ⟨A_m, hAm_fits, hAm_max⟩ :=
      exists_arc_maximizing p hR₀_pos hR₀_bd hD_pos hD_diam
        (fun r a => 2 * (m : ℝ) * r * sin (a / (m : ℝ)))
        (by fun_prop) hle_len_m A_wit hfits_wit hgt_m
    let x_m : ℝ := A_m.a / (m : ℝ)
    have hxm_pos : 0 < x_m := div_pos A_m.angle.1 hm_pos
    have hxm_hi : x_m ≤ π / (m : ℝ) := div_le_div_of_nonneg_right A_m.angle.2 hm_pos.le
    have hpi_m_le : π / (m : ℝ) ≤ π / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hm_real pi_pos.le
    have hxm_lt_pi : x_m < π := by linarith [pi_pos]
    let B_m : ChordData := ⟨A_m.center, A_m.middle, A_m.r, cos x_m, sin x_m⟩
    have hmx_m : (m : ℝ) * x_m = A_m.a := mul_div_cancel₀ A_m.a hm_pos.ne'
    have hBm_adm : admissible (region p) m B_m := by
      refine ⟨A_m.unit, A_m.pos, sin_pos_of_pos_of_lt_pi hxm_pos hxm_lt_pi,
        cos_sq_add_sin_sq x_m,
        cos_le_cos_of_nonneg_of_le_pi hxm_pos.le (by linarith [pi_pos]) hxm_hi, ?_⟩
      change capFits (region p) A_m.center A_m.middle A_m.r (cheb (cos x_m) m)
      rwa [cheb_cos, hmx_m]
    refine ⟨B_m, hBm_adm, ?_⟩
    intro C hC
    obtain ⟨hC_unit, hC_r, hC_s, hC_eq, hC_cos, hC_cap⟩ := hC
    have hCt_abs : |C.t| ≤ 1 :=
      abs_le_of_sq_add_sq_le (by norm_num) (by rw [hC_eq]; norm_num)
    have hCt_lt1 : C.t < 1 :=
      lt_of_sq_lt_sq_nonneg (by norm_num) (by linarith [hC_eq, sq_pos_of_pos hC_s])
    have hCt_bd : -1 ≤ C.t ∧ C.t < 1 := ⟨(abs_le.mp hCt_abs).1, hCt_lt1⟩
    let β_C : ℝ := arccos C.t
    have hβC_pos : 0 < β_C := arccos_pos.mpr hCt_bd.2
    have hβC_hi : β_C ≤ π / (m : ℝ) := by
      have h := arccos_le_arccos hC_cos
      rwa [arccos_cos (by positivity) (by linarith [pi_pos])] at h
    have htC : cos β_C = C.t := cos_arccos hCt_bd.1 hCt_bd.2.le
    have hsC : sin β_C = C.s := by
      rw [show sin β_C = √(1 - C.t ^ 2) from sin_arccos C.t,
        show 1 - C.t ^ 2 = C.s ^ 2 by linarith, Real.sqrt_sq hC_s.le]
    let A_C : CircularArc :=
      ⟨C.center, C.middle, hC_unit, C.r, hC_r, (m : ℝ) * β_C,
       ⟨mul_pos hm_pos hβC_pos, by simpa [mul_comm] using (le_div_iff₀ hm_pos).mp hβC_hi⟩⟩
    have hAC_fits : Fits (region p) A_C := by
      change capFits (region p) C.center C.middle C.r (cos ((m : ℝ) * β_C))
      rwa [← cheb_cos, htC]
    have hAC_div : A_C.a / (m : ℝ) = β_C := by
      change ((m : ℝ) * β_C) / (m : ℝ) = β_C
      exact mul_div_cancel_left₀ β_C hm_pos.ne'
    have hle := hAm_max A_C hAC_fits
    change score m C ≤ score m B_m
    dsimp only [score, B_m]
    rw [← hsC, ← hAC_div]
    exact hle

end OMA.P_mo_460021_R1_H1

theorem OMA.solution : OMA.R_mo_460021_R1.H1 :=
  OMA.P_mo_460021_R1_H1.h1_proof
