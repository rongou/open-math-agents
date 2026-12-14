import OMAStatements.S_mo_98736
import Mathlib

namespace OMA.S_mo_98736
open Filter
open scoped Topology
private noncomputable def F (n : ℕ) : ℝ := Int.fract ((n : ℝ) * Real.sqrt 3)
private noncomputable def Q (n : ℕ) : ℤ := ⌊(n : ℝ) * Real.sqrt 3⌋
private noncomputable def D (n r : ℕ) : ℤ := Q (n+3*r) - Q n - 3*Q r
private lemma splitF (n : ℕ) : (Q n : ℝ) + F n = (n : ℝ) * Real.sqrt 3 := by
  unfold Q F Int.fract
  ring
private lemma Fbounds (n : ℕ) : 0 ≤ F n ∧ F n < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
private lemma inc (n r : ℕ) : Q (n+r) - Q n - Q r = 0 ∨ Q (n+r) - Q n - Q r = 1 := by
  have h : ((Q (n+r) - Q n - Q r : ℤ) : ℝ) = F n + F r - F (n+r) := by
    push_cast
    have := splitF (n+r)
    push_cast at this
    linarith [splitF n, splitF r]
  have h₁ : (-1 : ℝ) < ((Q (n+r) - Q n - Q r : ℤ) : ℝ) := by linarith [(Fbounds n).1,(Fbounds r).1,(Fbounds (n+r)).2]
  have h₂ : ((Q (n+r) - Q n - Q r : ℤ) : ℝ) < 2 := by linarith [(Fbounds n).2,(Fbounds r).2,(Fbounds (n+r)).1]
  have : (-1 : ℤ) < Q (n+r) - Q n - Q r := by exact_mod_cast h₁
  have : Q (n+r) - Q n - Q r < 2 := by exact_mod_cast h₂
  omega
private lemma charD (n r : ℕ) (hn : 0<n) (hr : 0<r) : thirdDifference n r = 0 ↔ D n r = 0 ∨ D n r = 3 := by
  let a := Q (n+r) - Q n - Q r
  let b := Q (n+2*r) - Q (n+r) - Q r
  let c := Q (n+3*r) - Q (n+2*r) - Q r
  have ha : a=0 ∨ a=1 := inc n r
  have hb : b=0 ∨ b=1 := by simpa only [show n+r+r=n+2*r by omega] using inc (n+r) r
  have hc : c=0 ∨ c=1 := by simpa only [show n+2*r+r=n+3*r by omega] using inc (n+2*r) r
  have hd : D n r = a+b+c := by dsimp [D,a,b,c]; ring
  have he : thirdDifference n r = Real.sqrt 2 * ((n:ℝ)*(-(a:ℝ)+2*(b:ℝ)-(c:ℝ)) + 3*(r:ℝ)*((b:ℝ)-(c:ℝ))) := by
    unfold thirdDifference sequence
    dsimp [a,b,c,Q]
    push_cast
    ring
  rw [he, mul_eq_zero, hd]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hr' : 0 < (r:ℝ) := by positivity
  rcases ha with h|h <;> rw [h] <;> rcases hb with h|h <;> rw [h] <;> rcases hc with h|h <;> rw [h] <;> norm_num [hs] <;> linarith
private lemma balance (n r : ℕ) : (D n r : ℝ) = F n + 3*F r - F (n+3*r) := by
  unfold D
  push_cast
  have := splitF (n+3*r)
  push_cast at this
  linarith [splitF n, splitF r]
private lemma local_formula (r : ℕ) (hr : 0 < r) : ∃ c : ℝ, ∀ n : ℕ, 0 < n →
    (if thirdDifference n r = 0 then (1:ℝ) else 0) = max 0 (1-3*F r) + max 0 (3*F r-2) + c*(F (n+3*r)-F n) := by
  by_cases hl : 3*F r ≤ 1
  · refine ⟨1, fun n hn => ?_⟩
    simp only [max_eq_right (by linarith : 0 ≤ 1-3*F r), max_eq_left (by linarith : 3*F r-2 ≤ 0), charD n r hn hr]
    have H := balance n r
    have lo : (-1:ℝ) < (D n r : ℝ) := by linarith [(Fbounds n).1,(Fbounds r).1,(Fbounds (n+3*r)).2]
    have hi : (D n r : ℝ) < 2 := by linarith [(Fbounds n).2,(Fbounds (n+3*r)).1]
    have lo' : (-1:ℤ) < D n r := by exact_mod_cast lo
    have hi' : D n r < 2 := by exact_mod_cast hi
    have : D n r = 0 ∨ D n r = 1 := by omega
    rcases this with h|h <;> simp only [h] at H ⊢ <;> norm_num at H ⊢ <;> linarith
  · by_cases hh : 2 ≤ 3*F r
    · refine ⟨-1, fun n hn => ?_⟩
      simp only [max_eq_left (by linarith : 1-3*F r ≤ 0), max_eq_right (by linarith : 0 ≤ 3*F r-2), charD n r hn hr]
      have H := balance n r
      have lo : (1:ℝ) < (D n r : ℝ) := by linarith [(Fbounds n).1,(Fbounds (n+3*r)).2]
      have hi : (D n r : ℝ) < 4 := by linarith [(Fbounds n).2,(Fbounds r).2,(Fbounds (n+3*r)).1]
      have lo' : (1:ℤ) < D n r := by exact_mod_cast lo
      have hi' : D n r < 4 := by exact_mod_cast hi
      have : D n r = 2 ∨ D n r = 3 := by omega
      rcases this with h|h <;> simp only [h] at H ⊢ <;> norm_num at H ⊢ <;> linarith
    · refine ⟨0, fun n hn => ?_⟩
      simp only [max_eq_left (by linarith : 1-3*F r ≤ 0), max_eq_left (by linarith : 3*F r-2 ≤ 0), charD n r hn hr]
      have H := balance n r
      have lo : 0 < (D n r : ℝ) := by linarith [(Fbounds n).1,(Fbounds (n+3*r)).2]
      have hi : (D n r : ℝ) < 3 := by linarith [(Fbounds n).2,(Fbounds (n+3*r)).1]
      have : ¬ (D n r = 0 ∨ D n r = 3) := by rintro (h|h) <;> rw [h] at lo hi <;> norm_num at *
      simp [this]
private lemma shift_lim (d : ℕ) : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, (F (i+1+d)-F (i+1))) / (N:ℝ)) atTop (𝓝 0) := by
  let f := fun i : ℕ => F (i+1)
  have ht (N : ℕ) : (∑ i ∈ Finset.range N, (F (i+1+d)-F (i+1))) = (∑ i ∈ Finset.range d, f (N+i)) - ∑ i ∈ Finset.range d, f i := by
    have h := Finset.sum_range_add f N d
    have g := Finset.sum_range_add f d N
    rw [Nat.add_comm d N] at g
    simp only [Finset.sum_sub_distrib]
    have e : (∑ i ∈ Finset.range N, F (i+1+d)) = ∑ i ∈ Finset.range N, f (d+i) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [f]; congr 1 <;> omega
    rw [e]
    change _ - (∑ i ∈ Finset.range N, f i) = _
    linarith
  have bound (N : ℕ) : |∑ i ∈ Finset.range d, f (N+i) - ∑ i ∈ Finset.range d, f i| ≤ d := by
    have B (a : ℕ) : (0 ≤ ∑ i ∈ Finset.range d, f (a+i)) ∧ (∑ i ∈ Finset.range d, f (a+i)) ≤ d := by
      refine ⟨Finset.sum_nonneg (fun i _ => (Fbounds _).1), ?_⟩
      calc _ ≤ ∑ _i ∈ Finset.range d, (1:ℝ) := Finset.sum_le_sum fun i _ => (Fbounds _).2.le
           _ = _ := by simp
    have h := B 0
    simp only [Nat.zero_add] at h
    exact abs_le.mpr ⟨by linarith [(B N).1,h.2],by linarith [(B N).2,h.1]⟩
  apply squeeze_zero_norm (a := fun N : ℕ => (d:ℝ) / N)
  · intro N
    have hN' : |(N:ℝ)| = (N:ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_div, hN', ht]
    exact div_le_div_of_nonneg_right (bound N) (Nat.cast_nonneg N)
  · exact tendsto_const_div_atTop_nhds_zero_nat _

private lemma count_formula (r N : ℕ) (L c : ℝ) (hc : ∀ n : ℕ, 0<n → (if thirdDifference n r = 0 then (1:ℝ) else 0) = L+c*(F (n+3*r)-F n)) : proportion r N = ((N:ℝ)*L + c * ∑ i ∈ Finset.range N, (F (i+1+3*r)-F (i+1))) / N := by
  classical
  unfold proportion
  congr 1
  rw [Finset.card_filter]
  push_cast
  calc
    _ = ∑ i ∈ Finset.range N, (if thirdDifference (i+1) r = 0 then (1:ℝ) else 0) := by
      apply Finset.sum_bij' (fun n _ => n-1) (fun i _ => i+1) <;> simp_all [Finset.mem_Icc] <;> intros <;> omega
    _ = ∑ i ∈ Finset.range N, (L+c*(F (i+1+3*r)-F (i+1))) := Finset.sum_congr rfl fun i _ => hc _ (by omega)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
end OMA.S_mo_98736

open OMA.S_mo_98736 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := by
  intro r hr
  let L := max 0 (1-3*F r) + max 0 (3*F r-2)
  change Tendsto _ atTop (𝓝 L)
  obtain ⟨c,hc⟩ := local_formula r hr
  have ht := (tendsto_const_nhds (x := L)).add ((tendsto_const_nhds (x := c)).mul (shift_lim (3*r)))
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [count_formula r N L c hc]
  field_simp [show (N:ℝ) ≠ 0 by positivity] <;> ring
