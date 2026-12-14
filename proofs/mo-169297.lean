import OMAStatements.S_mo_169297
import Mathlib

open OMA.S_mo_169297

namespace OMA.P_mo_169297
open Finset

variable {n d k : ℕ}

lemma moves_pos (d k : ℕ) : (0:ℝ) < (moves d k : ℝ) := by
  unfold moves
  exact_mod_cast Fintype.card_pos

lemma moves_ge_one (d k : ℕ) : (1:ℝ) ≤ (moves d k : ℝ) := by
  unfold moves
  exact_mod_cast Fintype.card_pos

lemma eps_nonneg (d k : ℕ) : (0:ℝ) ≤ 1/(moves d k:ℝ) := by
  have := moves_pos d k
  positivity

lemma eps_le_one (d k : ℕ) : 1/(moves d k:ℝ) ≤ 1 := by
  rw [div_le_one (moves_pos d k)]
  exact moves_ge_one d k

lemma eps_pow_le_one (d k t : ℕ) : (1/(moves d k:ℝ))^t ≤ 1 :=
  pow_le_one₀ (eps_nonneg d k) (eps_le_one d k)

lemma surv_adj (t : ℕ) (x : Config n d k) (h : adjacent x) : survival t x = 0 := by
  cases t <;> simp only [survival, if_pos h]

lemma surv_zero_nadj (x : Config n d k) (h : ¬ adjacent x) : survival 0 x = 1 := by
  simp only [survival, if_neg h]

lemma surv_succ_nadj (t : ℕ) (x : Config n d k) (h : ¬ adjacent x) :
    survival (t+1) x = (∑ m : Move d k, survival t (advance x m))/(moves d k:ℝ) := by
  simp only [survival, if_neg h]

lemma surv_nonneg (t : ℕ) : ∀ x : Config n d k, 0 ≤ survival t x := by
  induction t with
  | zero =>
    intro x
    by_cases h : adjacent x
    · rw [surv_adj _ _ h]
    · rw [surv_zero_nadj _ h]; norm_num
  | succ t ih =>
    intro x
    by_cases h : adjacent x
    · rw [surv_adj _ _ h]
    · rw [surv_succ_nadj _ _ h]
      exact div_nonneg (Finset.sum_nonneg fun m _ => ih _) (moves_pos d k).le

lemma surv_le_one (t : ℕ) : ∀ x : Config n d k, survival t x ≤ 1 := by
  induction t with
  | zero =>
    intro x
    by_cases h : adjacent x
    · rw [surv_adj _ _ h]; norm_num
    · rw [surv_zero_nadj _ h]
  | succ t ih =>
    intro x
    by_cases h : adjacent x
    · rw [surv_adj _ _ h]; norm_num
    · rw [surv_succ_nadj _ _ h, div_le_one (moves_pos d k)]
      calc ∑ m : Move d k, survival t (advance x m)
          ≤ ∑ _m : Move d k, (1:ℝ) := Finset.sum_le_sum fun m _ => ih _
        _ = (moves d k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rfl

lemma surv_anti (x : Config n d k) : ∀ t : ℕ, survival (t+1) x ≤ survival t x := by
  intro t
  induction t generalizing x with
  | zero =>
    by_cases h : adjacent x
    · rw [surv_adj _ _ h, surv_adj _ _ h]
    · rw [surv_zero_nadj _ h]; exact surv_le_one _ _
  | succ t ih =>
    by_cases h : adjacent x
    · rw [surv_adj _ _ h, surv_adj _ _ h]
    · rw [surv_succ_nadj _ _ h, surv_succ_nadj _ _ h]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ih _) (moves_pos d k).le

lemma surv_add (W : ℝ) (t : ℕ) (hW : ∀ y : Config n d k, survival t y ≤ W) :
    ∀ (r : ℕ) (x : Config n d k), survival (r + t) x ≤ survival r x * W := by
  intro r
  induction r with
  | zero =>
    intro x
    by_cases h : adjacent x
    · rw [surv_adj _ _ h, surv_adj _ _ h, zero_mul]
    · rw [surv_zero_nadj _ h, one_mul, zero_add]; exact hW x
  | succ r ih =>
    intro x
    have e : r + 1 + t = (r + t) + 1 := by omega
    rw [e]
    by_cases h : adjacent x
    · rw [surv_adj _ _ h, surv_adj _ _ h, zero_mul]
    · rw [surv_succ_nadj _ _ h, surv_succ_nadj _ _ h, div_mul_eq_mul_div, Finset.sum_mul]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ih _) (moves_pos d k).le

lemma surv_mul (q : ℝ) (m : ℕ) (hq : 0 ≤ q) (hW : ∀ y : Config n d k, survival m y ≤ q) :
    ∀ (i : ℕ) (y : Config n d k), survival (i * m) y ≤ q ^ i := by
  intro i
  induction i with
  | zero =>
    intro y
    rw [zero_mul, pow_zero]
    exact surv_le_one 0 y
  | succ i ih =>
    intro y
    have e : (i+1) * m = m + i * m := by ring
    rw [e]
    calc survival (m + i*m) y ≤ survival m y * q^i := surv_add (q^i) (i*m) ih m y
      _ ≤ q * q^i := mul_le_mul_of_nonneg_right (hW y) (pow_nonneg hq i)
      _ = q^(i+1) := by ring

lemma surv_block (q : ℝ) (m : ℕ) (hq : 0 ≤ q) (hW : ∀ y : Config n d k, survival m y ≤ q)
    (i r : ℕ) (x : Config n d k) : survival (i*m + r) x ≤ q^i * survival r x := by
  calc survival (i*m + r) x = survival (r + i*m) x := by rw [add_comm]
    _ ≤ survival r x * q^i := surv_add (q^i) (i*m) (surv_mul q m hq hW i) r x
    _ = q^i * survival r x := mul_comm _ _

lemma block_sum (q : ℝ) (m : ℕ) (hq : 0 ≤ q) (hW : ∀ y : Config n d k, survival m y ≤ q)
    (j : ℕ) (x : Config n d k) :
    ∀ I : ℕ, ∑ t ∈ range ((j + I) * m), survival t x ≤
      ∑ t ∈ range (j * m), survival t x
        + q ^ j * (∑ i ∈ range I, q ^ i) * ∑ r ∈ range m, survival r x := by
  intro I
  induction I with
  | zero => simp
  | succ I ih =>
    have e : (j + (I + 1)) * m = (j + I) * m + m := by ring
    rw [e, Finset.sum_range_add, Finset.sum_range_succ]
    have hb : ∑ r ∈ range m, survival ((j + I) * m + r) x
        ≤ q ^ (j + I) * ∑ r ∈ range m, survival r x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => surv_block q m hq hW (j + I) r x
    rw [pow_add] at hb
    have e2 : q ^ j * (∑ i ∈ range I, q ^ i + q ^ I) * ∑ r ∈ range m, survival r x
        = q ^ j * (∑ i ∈ range I, q ^ i) * ∑ r ∈ range m, survival r x
          + q ^ j * q ^ I * ∑ r ∈ range m, survival r x := by ring
    rw [e2]
    linarith

lemma geom_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (I : ℕ) :
    ∑ i ∈ range I, q ^ i ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := geom_sum_mul_neg q I
  have h2 := pow_nonneg hq0 I
  linarith

lemma partial_bound (q : ℝ) (m : ℕ) (hm : 0 < m) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hW : ∀ y : Config n d k, survival m y ≤ q) (j : ℕ) (x : Config n d k) (A : ℝ)
    (hA : ∑ r ∈ range m, survival r x ≤ A) (N : ℕ) :
    ∑ t ∈ range N, survival t x
      ≤ ∑ t ∈ range (j * m), survival t x + q ^ j * (A / (1 - q)) := by
  have hN : N ≤ (j + N) * m :=
    calc N ≤ j + N := Nat.le_add_left N j
      _ = (j + N) * 1 := (Nat.mul_one _).symm
      _ ≤ (j + N) * m := Nat.mul_le_mul_left _ hm
  have h1 : ∑ t ∈ range N, survival t x ≤ ∑ t ∈ range ((j + N) * m), survival t x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [Finset.mem_range] at ht ⊢
      omega
    · intro t _ _; exact surv_nonneg t x
  have h2 := block_sum q m hq0 hW j x N
  have h3 := geom_le q hq0 hq1 N
  have hA0 : 0 ≤ ∑ r ∈ range m, survival r x := Finset.sum_nonneg fun r _ => surv_nonneg r x
  have hpos : 0 < 1 - q := by linarith
  have h4 : (∑ i ∈ range N, q ^ i) * ∑ r ∈ range m, survival r x ≤ 1 / (1 - q) * A :=
    mul_le_mul h3 hA hA0 (by positivity)
  have h5 : q ^ j * ((∑ i ∈ range N, q ^ i) * ∑ r ∈ range m, survival r x)
      ≤ q ^ j * (1 / (1 - q) * A) :=
    mul_le_mul_of_nonneg_left h4 (pow_nonneg hq0 j)
  have e : q ^ j * (A / (1 - q)) = q ^ j * (1 / (1 - q) * A) := by ring
  have e' : q ^ j * (∑ i ∈ range N, q ^ i) * ∑ r ∈ range m, survival r x
      = q ^ j * ((∑ i ∈ range N, q ^ i) * ∑ r ∈ range m, survival r x) := by ring
  rw [e]
  rw [e'] at h2
  linarith

lemma step_bound (t : ℕ) (x : Config n d k) (m : Move d k)
    (h : survival t (advance x m) ≤ 1 - (1/(moves d k:ℝ))^t) :
    survival (t+1) x ≤ 1 - (1/(moves d k:ℝ))^(t+1) := by
  by_cases ha : adjacent x
  · rw [surv_adj _ _ ha]
    linarith [eps_pow_le_one d k (t+1)]
  · rw [surv_succ_nadj _ _ ha]
    have hM := moves_pos d k
    have hs : ∑ m' : Move d k, survival t (advance x m')
        ≤ (moves d k : ℝ) - (1/(moves d k:ℝ))^t := by
      calc ∑ m' : Move d k, survival t (advance x m')
          ≤ ∑ m' : Move d k, ((1:ℝ) - if m' = m then (1/(moves d k:ℝ))^t else 0) := by
            apply Finset.sum_le_sum
            intro m' _
            by_cases e : m' = m
            · rw [if_pos e, e]; exact h
            · rw [if_neg e, sub_zero]; exact surv_le_one _ _
        _ = (moves d k : ℝ) - (1/(moves d k:ℝ))^t := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ m),
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            rfl
    calc (∑ m' : Move d k, survival t (advance x m')) / (moves d k : ℝ)
        ≤ ((moves d k : ℝ) - (1/(moves d k:ℝ))^t) / (moves d k : ℝ) :=
          div_le_div_of_nonneg_right hs hM.le
      _ = 1 - (1/(moves d k:ℝ))^(t+1) := by
          rw [pow_succ, sub_div, div_self hM.ne']
          ring

lemma val_pred (a : ZMod (n+2)) (h : a.val ≠ 0) : (a - 1).val + 1 = a.val := by
  have h1 : (1 : ZMod (n+2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (a - 1).val = a.val - (1 : ZMod (n+2)).val := ZMod.val_sub (by rw [h1]; omega)
  rw [h2, h1]; omega

lemma adj_of_zero (x : Config n d k)
    (h : ∀ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val = 0) : adjacent x := by
  refine ⟨0, 1, Fin.zero_ne_one, 0, true, ?_⟩
  funext j
  have h1 := (ZMod.val_eq_zero _).mp (h j)
  exact (sub_eq_zero.mp h1).symm

lemma defic_step (x : Config n d k) (j0 : Fin (d+1))
    (hj0 : (shift (x 1) 0 true j0 - x 0 j0).val ≠ 0) :
    ∑ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val =
      ∑ j : Fin (d+1), (shift (advance x ((0 : Fin (k+2)), j0, true) 1) 0 true j
        - advance x ((0 : Fin (k+2)), j0, true) 0 j).val + 1 := by
  have hy1 : advance x ((0 : Fin (k+2)), j0, true) 1 = x 1 := by
    unfold advance
    exact Function.update_of_ne (Fin.zero_ne_one.symm) _ _
  have hy0 : ∀ j, advance x ((0 : Fin (k+2)), j0, true) 0 j
      = if j = j0 then x 0 j0 + 1 else x 0 j := by
    intro j
    simp [advance, shift, Function.update_apply]
  have key : ∀ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val =
      (shift (advance x ((0 : Fin (k+2)), j0, true) 1) 0 true j
        - advance x ((0 : Fin (k+2)), j0, true) 0 j).val + (if j = j0 then 1 else 0) := by
    intro j
    rw [hy1, hy0]
    by_cases e : j = j0
    · rw [if_pos e, if_pos e, e, ← sub_sub]
      exact (val_pred _ hj0).symm
    · rw [if_neg e, if_neg e, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ j0)]

lemma reach : ∀ (c : ℕ) (x : Config n d k),
    ∑ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val ≤ c →
    survival c x ≤ 1 - (1/(moves d k:ℝ))^c := by
  intro c
  induction c with
  | zero =>
    intro x hx
    have hadj : adjacent x := by
      apply adj_of_zero
      intro j
      exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hx) j (Finset.mem_univ j)
    rw [surv_adj _ _ hadj]; simp
  | succ c ih =>
    intro x hx
    by_cases hadj : adjacent x
    · rw [surv_adj _ _ hadj]; linarith [eps_pow_le_one d k (c+1)]
    · by_cases hz : ∀ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val = 0
      · exact absurd (adj_of_zero x hz) hadj
      · rw [not_forall] at hz
        obtain ⟨j0, hj0⟩ := hz
        apply step_bound c x ((0 : Fin (k+2)), j0, true)
        apply ih
        have hs := defic_step x j0 hj0
        omega

lemma defic_le (x : Config n d k) :
    ∑ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val ≤ block n d := by
  unfold block
  calc ∑ j : Fin (d+1), (shift (x 1) 0 true j - x 0 j).val
      ≤ ∑ _j : Fin (d+1), (n+2) := Finset.sum_le_sum fun j _ => (ZMod.val_lt _).le
    _ = (d+1)*(n+2) := by simp

lemma surv_B (x : Config n d k) : survival (block n d) x ≤ 1 - unitError n d k := by
  unfold unitError
  exact reach _ x (defic_le x)

lemma u_pos : 0 < unitError n d k := by
  unfold unitError
  have := moves_pos d k
  positivity

lemma u_le_one : unitError n d k ≤ 1 := by
  unfold unitError
  exact eps_pow_le_one _ _ _

lemma block_pos : 0 < block n d := by
  unfold block
  positivity

lemma tail_eq (t : ℕ) : ∀ x : Config n d k, tail t x = survival t x := by
  induction t with
  | zero =>
    intro x
    simp [tail, pathSafe, survival]
  | succ t ih =>
    intro x
    by_cases h : adjacent x
    · rw [surv_adj _ _ h]
      simp [tail, pathSafe, h]
    · rw [surv_succ_nadj _ _ h]
      have e1 : ∑ w : Fin (t+1) → Move d k, pathSafe (t+1) x w
          = ∑ m : Move d k, ∑ w : Fin t → Move d k, pathSafe t (advance x m) w := by
        rw [← Fintype.sum_prod_type']
        symm
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ => Move d k))
        rintro ⟨m, w⟩
        simp [pathSafe, h, Fin.consEquiv]
      have e2 : ∀ m : Move d k, survival t (advance x m)
          = (∑ w : Fin t → Move d k, pathSafe t (advance x m) w)/(moves d k:ℝ)^t :=
        fun m => (ih (advance x m)).symm
      unfold tail
      rw [e1]
      simp only [e2]
      rw [pow_succ, ← Finset.sum_div, div_div]

end OMA.P_mo_169297

open OMA.P_mo_169297

theorem OMA.solution : type_of% @OMA.S_mo_169297.main := by
  intro n d k
  have hu0 := u_pos (n:=n) (d:=d) (k:=k)
  have hu1 := u_le_one (n:=n) (d:=d) (k:=k)
  have hB : ∀ y : Config n d k, survival (block n d) y ≤ 1 - unitError n d k := surv_B
  have hBpos : 0 < block n d := block_pos
  have hmean : ∀ x : Config n d k, mean x = ∑' t, survival t x := fun x => by
    unfold mean
    exact tsum_congr (fun t => tail_eq t x)
  refine ⟨fun t x => tail_eq t x, ?_, ?_⟩
  · intro j x
    have hA : ∑ r ∈ Finset.range (block n d), survival r x ≤ (block n d : ℝ) := by
      calc ∑ r ∈ Finset.range (block n d), survival r x
          ≤ ∑ _r ∈ Finset.range (block n d), (1:ℝ) :=
            Finset.sum_le_sum fun r _ => surv_le_one r x
        _ = (block n d : ℝ) := by simp
    have hpart : ∀ N, ∑ t ∈ Finset.range N, survival t x ≤
        ∑ t ∈ Finset.range (j * block n d), survival t x
          + (1-unitError n d k)^j*((block n d : ℝ)/unitError n d k) := by
      intro N
      have h := partial_bound (1 - unitError n d k) (block n d) hBpos (by linarith)
        (by linarith) hB j x _ hA N
      rwa [sub_sub_cancel] at h
    have hsum : Summable (fun t => survival t x) :=
      summable_of_sum_range_le (fun t => surv_nonneg t x) hpart
    rw [hmean]
    refine ⟨?_, ?_⟩
    · exact hsum.sum_le_tsum (Finset.range (j * block n d)) (fun t _ => surv_nonneg t x)
    · exact Real.tsum_le_of_sum_range_le (fun t => surv_nonneg t x) hpart
  · intro m hm
    show worst (@survival n d k m) < 1 ∧ worst (@partialMean n d k m) ≤ worst (@mean n d k) ∧
      worst (@mean n d k) ≤ worst (@partialMean n d k m) / (1 - worst (@survival n d k m))
    have x0 : Config n d k := fun _ _ => 0
    have hq1 : ∀ y : Config n d k, survival m y ≤ 1 - unitError n d k := fun y =>
      le_trans (antitone_nat_of_succ_le (f := fun t => survival t y) (surv_anti y) hm) (hB y)
    have hWq : ∀ y : Config n d k, survival m y ≤ worst (@survival n d k m) := fun y =>
      Finset.le_sup' (@survival n d k m) (Finset.mem_univ y)
    have hqlt : worst (@survival n d k m) < 1 := by
      unfold worst
      rw [Finset.sup'_lt_iff]
      intro y _
      linarith [hq1 y]
    have hq0 : 0 ≤ worst (@survival n d k m) := le_trans (surv_nonneg m x0) (hWq x0)
    have hmpos : 0 < m := lt_of_lt_of_le hBpos hm
    have hPa : ∀ y : Config n d k, partialMean m y ≤ worst (@partialMean n d k m) := fun y =>
      Finset.le_sup' (@partialMean n d k m) (Finset.mem_univ y)
    have hbound : ∀ (x : Config n d k) (N : ℕ), ∑ t ∈ Finset.range N, survival t x
        ≤ worst (@partialMean n d k m) / (1 - worst (@survival n d k m)) := by
      intro x N
      have h := partial_bound (worst (@survival n d k m)) m hmpos hq0 hqlt hWq 0 x
        (worst (@partialMean n d k m)) (hPa x) N
      rw [zero_mul, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul] at h
      exact h
    have hsummable : ∀ x : Config n d k, Summable (fun t => survival t x) := fun x =>
      summable_of_sum_range_le (fun t => surv_nonneg t x) (hbound x)
    refine ⟨hqlt, ?_, ?_⟩
    · refine Finset.sup'_le _ _ (fun y _ => ?_)
      refine le_trans ?_ (Finset.le_sup' (@mean n d k) (Finset.mem_univ y))
      rw [hmean]
      exact (hsummable y).sum_le_tsum (Finset.range m) (fun t _ => surv_nonneg t y)
    · refine Finset.sup'_le _ _ (fun y _ => ?_)
      rw [hmean]
      exact Real.tsum_le_of_sum_range_le (fun t => surv_nonneg t y) (hbound y)
