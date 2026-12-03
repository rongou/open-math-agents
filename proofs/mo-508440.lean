import OMAStatements.S_mo_508440
import Mathlib
open Finset OMA.S_mo_508440
theorem OMA.solution : type_of% @OMA.S_mo_508440.main := by
  classical
  intro n hn ε he
  let L : ℝ := (n+1:ℝ)^2 / ε + n + 2
  have hL : (n:ℝ)+1 ≤ L := by dsimp [L]; linarith [div_nonneg (sq_nonneg ((n:ℝ)+1)) he.le]
  have hL0 : 1 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hLp : 0 < L := by linarith
  have hbudget : ((n:ℝ)+1)*n ≤ ε*(L+n) := by
    dsimp [L]; field_simp; nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n]
  let g : Game Bool (Option (Fin n)) := {
    N := fun _ => univ
    alloc := fun s v => if s then (if v = none then 0 else 1) else (if v = none then L else 0)
    val := fun s => if s then 0 else L
    frac := fun s => if s then 1 else 1/L^2
    pos := by intro s v; split <;> split <;> linarith
    off := by simp
    valpos := by intro s; split <;> linarith
    bounds := by intro s; cases s <;> simp [Set.mem_Icc, one_div, inv_nonneg, sq_nonneg, inv_le_one_of_one_le₀ (show 1 ≤ L^2 by nlinarith)] }
  have hstake (v : Option (Fin n)) : stake g v = if v = none then L else 1 := by cases v <;> simp [stake,g]
  have hsum : ∑ v, stake g v = L+n := by simp [Fintype.sum_option,hstake]
  refine ⟨g, ?_, ⟨false,rfl⟩, by rw [hsum]; positivity, ?_⟩
  · intro s A hA ha
    cases s
    · simp [g] at ha ⊢; split_ifs at * <;> simp_all <;> linarith [mul_pos (inv_pos.mpr (sq_pos_of_pos hLp)) hLp]
    · exact sum_nonneg (fun v _ => g.pos true v)
  · intro w hw hs
    have hcore := hw none
    simp [hstake] at hcore
    have htot : (n+1:ℝ)*L ≤ ∑ v, w v := by
      by_cases hall : ∀ i : Fin n, L ≤ w (some i)
      · rw [Fintype.sum_option]; have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hall i); simp at h; linarith
      · push_neg at hall
        obtain ⟨i,hi⟩ := hall
        have hnot : ¬ 1/L^2 * (∑ v, w v) ≤ w (some i) := by
          intro h
          have hh := hs {some i} {false} (by simpa [g] using h)
          simp [g] at hh; linarith
        have hp := hw (some i); simp [hstake] at hp
        have ht : L^2 ≤ ∑ v, w v := by
          have : w (some i) < (∑ v, w v)/L^2 := by simpa [div_eq_inv_mul,one_div] using lt_of_not_ge hnot
          have := (lt_div_iff₀ (show 0<L^2 by positivity)).mp (hp.trans_lt this); linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) hLp.le]
    rw [sum_sub_distrib, hsum]; nlinarith
