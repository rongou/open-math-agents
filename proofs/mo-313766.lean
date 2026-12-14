import OMAStatements.S_mo_313766
import Mathlib

open Filter Topology

namespace OMA_Helpers

open OMA.S_mo_313766

lemma pow_ratio {C u v : ℝ} (hC : 0 < C) (hv : 0 < v)
    (h : ∀ n : ℕ, C⁻¹ ≤ u ^ n / v ^ n ∧ u ^ n / v ^ n ≤ C) : u = v := by
  obtain ⟨r, hr0⟩ : ∃ r, r = u / v := ⟨_, rfl⟩
  have hr : ∀ n : ℕ, C⁻¹ ≤ r ^ n ∧ r ^ n ≤ C := by
    intro n; rw [hr0, div_pow]; exact h n
  have rpos : 0 < r := by
    have := (hr 1).1
    simp only [pow_one] at this
    exact lt_of_lt_of_le (inv_pos.2 hC) this
  have hle : r ≤ 1 := by
    by_contra hlt
    have hlt' : 1 < r := not_le.1 hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt'
    linarith [(hr n).2]
  have hge : 1 ≤ r := by
    by_contra hlt
    have hlt' : r < 1 := not_le.1 hlt
    have h1 : 1 < r⁻¹ := by
      rw [← one_div, lt_div_iff₀ rpos]; linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
    rw [inv_pow] at hn
    have hp : 0 < r ^ n := pow_pos rpos n
    have h2 := mul_lt_mul_of_pos_right hn hp
    rw [inv_mul_cancel₀ hp.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left (hr n).1 hC.le
    rw [mul_inv_cancel₀ hC.ne'] at h3
    linarith
  have : r = 1 := le_antisymm hle hge
  rw [this] at hr0
  exact (div_eq_one_iff_eq hv.ne').1 hr0.symm

lemma weight (f : Potential) (p : ℝ) (h : Gibbs f p) :
    ∃ P : ℝ, ∀ c : Bool, (if c then p else 1 - p) = Real.exp (-P + f (fun _ => c)) := by
  obtain ⟨h0, h1, C, P, hC, H⟩ := h
  refine ⟨P, fun c => ?_⟩
  apply pow_ratio hC (Real.exp_pos _)
  intro n
  have := H (fun _ => c) n
  have hshift : ∀ i, shiftBy i (fun _ : ℕ => c) = fun _ => c := fun i => rfl
  simp only [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.prod_const] at this
  have he : Real.exp (-(n : ℝ) * P + n * f (fun _ => c)) = Real.exp (-P + f (fun _ => c)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he] at this
  exact this

lemma formula (f : Potential) (p : ℝ) (h : Gibbs f p) :
    p = Real.exp (f (fun _ => true)) / (Real.exp (f (fun _ => true)) + Real.exp (f (fun _ => false))) := by
  obtain ⟨P, hP⟩ := weight f p h
  have h1 := hP true
  have h2 := hP false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [Real.exp_add] at h1 h2
  have hpos : 0 < Real.exp (f (fun _ => true)) + Real.exp (f (fun _ => false)) := by positivity
  rw [eq_div_iff hpos.ne']
  have hs : Real.exp (-P) * Real.exp (f (fun _ => true)) + Real.exp (-P) * Real.exp (f (fun _ => false)) = 1 := by
    linarith
  rw [h1]
  calc Real.exp (-P) * Real.exp (f fun _ => true) * (Real.exp (f fun _ => true) + Real.exp (f fun _ => false))
      = Real.exp (f fun _ => true) * (Real.exp (-P) * Real.exp (f (fun _ => true)) + Real.exp (-P) * Real.exp (f (fun _ => false))) := by ring
    _ = _ := by rw [hs, mul_one]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_313766.main := by
  intro f g p q hf hg hT
  have hev : ∀ c : Bool, Tendsto (fun n => f n (fun _ => c)) atTop (𝓝 (g (fun _ => c))) := by
    intro c
    exact ((BoundedContinuousFunction.lipschitz_eval_const (fun _ : ℕ => c)).continuous.tendsto g).comp hT
  have hpq : Tendsto p atTop (𝓝 q) := by
    have e1 := OMA_Helpers.formula g q hg
    have e2 : p = fun n => Real.exp (f n (fun _ => true)) / (Real.exp (f n (fun _ => true)) + Real.exp (f n (fun _ => false))) :=
      funext fun n => OMA_Helpers.formula (f n) (p n) (hf n)
    rw [e2, e1]
    have ht := (Real.continuous_exp.tendsto _).comp (hev true)
    have hs := (Real.continuous_exp.tendsto _).comp (hev false)
    exact ht.div (ht.add hs) (by positivity)
  have hc : Continuous OMA.S_mo_313766.entropy := by
    unfold OMA.S_mo_313766.entropy
    exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  exact (hc.tendsto q).comp hpq
