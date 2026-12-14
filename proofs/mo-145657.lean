import OMAStatements.S_mo_145657

open OMA.S_mo_145657

namespace OMA.P_mo_145657

def tri (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

def dt (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma dot_eq (u v : Fin 3 → ℝ) : u ⬝ᵥ v = dt u v := by
  simp [dotProduct, Fin.sum_univ_three, dt]

lemma li_iff (u v w : Fin 3 → ℝ) : LinearIndependent ℝ ![u, v, w] ↔ tri u v w ≠ 0 := by
  have h := Matrix.linearIndependent_rows_iff_isUnit (K := ℝ)
    (A := (Matrix.of ![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ))
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  have e : tri u v w = (Matrix.of ![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    rw [Matrix.det_fin_three]
    simp only [tri, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail]
    simp
    ring
  rw [e]
  exact h

lemma tri_smul (a b c : ℝ) (u v w : Fin 3 → ℝ) :
    tri (a • u) (b • v) (c • w) = a * b * c * tri u v w := by
  simp [tri]; ring

lemma tri_left (u v w : Fin 3 → ℝ) (h : tri u v w ≠ 0) : dt u u ≠ 0 := by
  intro hu
  unfold dt at hu
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  apply h
  simp [tri, h0, h1, h2]

lemma tri_rot (u v w : Fin 3 → ℝ) : tri u v w = tri v w u := by
  simp [tri]; ring

end OMA.P_mo_145657

open OMA.P_mo_145657 in
theorem OMA.solution : type_of% @OMA.S_mo_145657.main := by
  rintro ⟨F, hperp, hind⟩
  have hnorm : ∀ v : Fin 3 → ℝ, dt v v ≠ 0 →
      ((1 / Real.sqrt (dt v v)) • v) ⬝ᵥ ((1 / Real.sqrt (dt v v)) • v) = 1 := by
    intro v hv
    have hpos : 0 < dt v v := lt_of_le_of_ne (by unfold dt; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]) (Ne.symm hv)
    rw [dotProduct_smul, smul_dotProduct, dot_eq, smul_eq_mul, smul_eq_mul]
    have hs := Real.mul_self_sqrt hpos.le
    have hs' : 0 < Real.sqrt (dt v v) := Real.sqrt_pos.mpr hpos
    field_simp
    linarith
  have hcpos : ∀ v : Fin 3 → ℝ, dt v v ≠ 0 → (1 / Real.sqrt (dt v v)) ≠ 0 := by
    intro v hv
    have hpos : 0 < dt v v := lt_of_le_of_ne (by unfold dt; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]) (Ne.symm hv)
    have hs' : 0 < Real.sqrt (dt v v) := Real.sqrt_pos.mpr hpos
    positivity
  classical
  obtain ⟨G, hG1, hG2, hG3⟩ : ∃ G : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      (∀ v, dt (G v) v = 0) ∧ (∀ v, dt v v ≠ 0 → dt (G v) (G v) = 1) ∧
      (∀ u v w, tri u v w ≠ 0 → tri (G u) (G v) (G w) ≠ 0) := by
    refine ⟨fun v => if h : dt v v = 0 then 0 else
      (F ⟨(1 / Real.sqrt (dt v v)) • v, hnorm v h⟩).1, ?_, ?_, ?_⟩
    · intro v
      by_cases h : dt v v = 0
      · dsimp only; rw [dif_pos h]; simp [dt]
      · dsimp only; rw [dif_neg h]
        have := hperp ⟨(1 / Real.sqrt (dt v v)) • v, hnorm v h⟩
        rw [dotProduct_smul, dot_eq, smul_eq_mul] at this
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' (hcpos v h)
        · exact h'
    · intro v h
      dsimp only; rw [dif_neg h]
      rw [← dot_eq]
      exact (F _).2
    · intro u v w H
      have hu := tri_left u v w H
      have hv := tri_left v w u (by rw [← tri_rot]; exact H)
      have hw := tri_left w u v (by rw [← tri_rot, ← tri_rot]; exact H)
      dsimp only; rw [dif_neg hu, dif_neg hv, dif_neg hw]
      rw [← li_iff]
      apply hind
      rw [li_iff]
      simp only
      rw [tri_smul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hcpos u hu) (hcpos v hv)) (hcpos w hw)) H
  -- key lemma
  have L : ∀ x1 x2, dt x1 (G x2) * dt x2 (G x1) = 0 := by
    intro x1 x2
    by_contra hne
    set a := G x1 with ha
    set b := G x2 with hb
    let n : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
    have h1 := hG1 x1
    have h2 := hG1 x2
    have key : tri n x1 x2 = dt a x1 * dt b x2 - dt x2 a * dt x1 b := by
      simp [tri, dt, n]; ring
    have hk : tri n x1 x2 ≠ 0 := by
      rw [key, ← ha, ← hb] at *
      rw [h1, h2]; intro hh; apply hne; linarith
    have := hG3 n x1 x2 hk
    apply this
    have := hG1 n
    rw [← ha, ← hb]
    have e : tri (G n) a b = dt (G n) n := by simp [tri, dt, n]; ring
    rw [e, this]
  -- chain
  obtain ⟨y, hy⟩ : ∃ y, G ![1, 0, 0] = y := ⟨_, rfl⟩
  have hy0 : y 0 = 0 := by have := hG1 ![1, 0, 0]; rw [hy] at this; simp [dt] at this; linarith
  have hyy : y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have := hG2 ![1, 0, 0] (by simp [dt]); rw [hy] at this; simp [dt] at this
    rw [hy0] at this; nlinarith
  obtain ⟨u, hu⟩ : ∃ u, G ![1, y 1, y 2] = u := ⟨_, rfl⟩
  have hu0 : u 0 = 0 := by
    have := L ![1, 0, 0] ![1, y 1, y 2]
    have h2 : dt ![1, y 1, y 2] (G ![1, 0, 0]) = 1 := by rw [hy]; simp [dt]; nlinarith
    rw [h2, mul_one, hu] at this
    simp [dt] at this; exact this
  have hu1 : u 1 * y 1 + u 2 * y 2 = 0 := by
    have := hG1 ![1, y 1, y 2]; rw [hu] at this; simp [dt, hu0] at this; linarith
  have huu : u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := hG2 ![1, y 1, y 2] (by simp [dt]; nlinarith); rw [hu] at this
    simp [dt, hu0] at this; nlinarith
  obtain ⟨v, hv⟩ : ∃ v, G ![1, y 1 - y 2, y 2 + y 1] = v := ⟨_, rfl⟩
  have hv0 : v 0 = 0 := by
    have := L ![1, 0, 0] ![1, y 1 - y 2, y 2 + y 1]
    have h2 : dt ![1, y 1 - y 2, y 2 + y 1] (G ![1, 0, 0]) = 1 := by
      rw [hy]; simp [dt, hy0]; nlinarith
    rw [h2, mul_one, hv] at this
    simp [dt] at this; exact this
  have hs : (-(y 2) * u 1 + y 1 * u 2) ^ 2 = 1 := by nlinarith
  have hv1 : v 1 * y 1 + v 2 * y 2 = 0 := by
    have := L ![1, y 1, y 2] ![1, y 1 - y 2, y 2 + y 1]
    have h2 : dt ![1, y 1 - y 2, y 2 + y 1] (G ![1, y 1, y 2]) ≠ 0 := by
      rw [hu]; simp [dt, hu0]; intro hh; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · rw [hv] at h; simp [dt, hv0] at h; linarith
    · exact absurd h h2
  have hv2 : -(y 2) * v 1 + y 1 * v 2 = 0 := by
    have := hG1 ![1, y 1 - y 2, y 2 + y 1]; rw [hv] at this; simp [dt, hv0] at this; linarith
  have hvv : v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := hG2 ![1, y 1 - y 2, y 2 + y 1]
      (by simp [dt]; nlinarith [sq_nonneg (y 1 - y 2), sq_nonneg (y 2 + y 1)])
    rw [hv] at this; simp [dt, hv0] at this; nlinarith
  nlinarith [sq_nonneg (v 1 * y 1 + v 2 * y 2), sq_nonneg (-(y 2) * v 1 + y 1 * v 2)]
