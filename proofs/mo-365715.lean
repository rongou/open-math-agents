import OMAStatements.S_mo_365715
import Mathlib

-- Problem: mo-365715
-- Upstream: https://mathoverflow.net/questions/365715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_365715

variable {X : Type} {d : X → X → ℝ} {T : X → X} {l s : ℝ}

lemma contract (hl : 0 ≤ l) (h : ∀ x y, d (T x) (T y) ≤ l * d x y)
    (n : ℕ) (x y : X) : d (T^[n] x) (T^[n] y) ≤ l ^ n * d x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih hl)

lemma recurBound (hs : 0 < s) (hl : 0 ≤ l)
    (h : ∀ x y, d (T x) (T y) ≤ l * d x y)
    (tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (x : X) (k : ℕ) (hk : 0 < k) (B : ℝ)
    (base : ∀ n < k, d x (T^[n] x) ≤ B)
    (step : s * d x (T^[k] x) ≤ (1 - s * l ^ k) * B)
    (n : ℕ) : d x (T^[n] x) ≤ B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · exact base n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have hm := ih m (by omega)
    rw [Function.iterate_add_apply]
    apply (tri _ (T^[k] x) _).trans
    have H := (contract hl h k x (T^[m] x)).trans
      (mul_le_mul_of_nonneg_left hm (pow_nonneg hl k))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl H) hs.le).trans (by linarith)

lemma uniqueLimit (hs : 0 < s) (nn : ∀ x y, 0 ≤ d x y)
    (sep : ∀ x y, d x y = 0 ↔ x = y) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (u : ℕ → X) (x y : X)
    (hx : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < ε)
    (hy : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) y < ε) : x = y := by
  by_contra h
  have hp := lt_of_le_of_ne (nn x y) (Ne.symm (mt (sep x y).mp h))
  have he : 0 < d x y / s / 2 := by positivity
  obtain ⟨m, hm⟩ := hx _ he
  obtain ⟨n, hn⟩ := hy _ he
  have ht := tri x (u (max m n)) y
  rw [sym x (u (max m n)), mul_comm, ← div_le_iff₀ hs] at ht
  linarith [hm _ (le_max_left m n), hn _ (le_max_right m n)]

end OMA.Aux_mo_365715

open OMA.Aux_mo_365715

theorem OMA.solution : type_of% @OMA.S_mo_365715.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X d s hs nn sep sym tri complete T l hl hl1 h x
    have sp : 0 < s := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr sp) hl1
    have hks := (lt_div_iff₀ sp).mp hk
    have kp : 0 < k := by
      by_contra! hz
      rw [show k = 0 by omega, pow_zero, one_mul] at hks
      linarith
    have den : 0 < 1 - s * l ^ k := by linarith
    obtain ⟨C, hc⟩ := ((Set.finite_Iio k).image (fun n => d x (T^[n] x))).bddAbove
    let B := max C (s * d x (T^[k] x) / (1 - s * l ^ k))
    have bound : ∀ n : ℕ, d x (T^[n] x) ≤ B := by
      apply recurBound sp hl h tri x k kp
      · intro n hn
        exact (hc ⟨n, hn, rfl⟩).trans (le_max_left _ _)
      · rw [mul_comm (1 - _), ← div_le_iff₀ den]
        exact le_max_right _ _
    have small : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m, d (T^[m] x) (T^[n] x) < ε := by
      intro ε he
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hl hl1).mul_const B
      rw [zero_mul] at ht
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
      refine ⟨N, fun m hm n hn => ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Function.iterate_add_apply]
      exact lt_of_le_of_lt ((contract hl h m x _).trans
        (mul_le_mul_of_nonneg_left (bound r) (pow_nonneg hl m))) (hN m hm)
    obtain ⟨a, ha⟩ := complete (fun n => T^[n] x) (by
      intro ε he
      obtain ⟨N, hN⟩ := small ε he
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with hmn | hnm
      · exact hN m hm n hmn
      · rw [sym]
        exact hN n hn m hnm)
    have fixA : T a = a := by
      apply uniqueLimit sp nn sep sym tri (fun n => T^[n+1] x)
      · intro ε he
        obtain ⟨N, hN⟩ := ha ε he
        refine ⟨N, fun n hn => ?_⟩
        rw [Function.iterate_succ_apply']
        exact lt_of_le_of_lt ((h _ _).trans (mul_le_of_le_one_left (nn _ _) hl1.le)) (hN n hn)
      · intro ε he
        obtain ⟨N, hN⟩ := ha ε he
        exact ⟨N, fun n hn => hN (n+1) (by omega)⟩
    refine ⟨a, fixA, ?_, ha⟩
    intro y hy
    have hh := h y a
    rw [hy, fixA] at hh
    apply (sep y a).mp
    nlinarith [nn y a]
  · intro X d s hs nn diag tri T l hl hsl h
    have sp : 0 < s := by linarith
    have den : 0 < 1 - s * l := by linarith
    constructor
    · intro x m n hmn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have bound : d x (T^[r] x) ≤ s * d x (T x) / (1 - s * l) := by
        apply recurBound sp hl h tri x 1 (by decide)
        · intro i hi
          rw [show i = 0 by omega, Function.iterate_zero_apply, diag]
          have := nn x (T x)
          positivity
        · rw [pow_one, Function.iterate_one, mul_div_cancel₀ _ den.ne']
      rw [Function.iterate_add_apply]
      apply (contract hl h m x _).trans
      exact (mul_le_mul_of_nonneg_left bound (pow_nonneg hl m)).trans_eq (by ring)
    · intro x a ha m
      have H := contract hl h m x a
      rwa [Function.iterate_fixed ha] at H
  · dsimp
    refine ⟨fun x y => sq_nonneg _, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp [sub_eq_zero]
    · intro x y
      ring
    · intro x y z
      nlinarith [sq_nonneg (x - 2*y + z)]
    · intro s hs
      norm_num
      linarith
  · intro X d s hs nn sep sym tri
    exact uniqueLimit hs nn sep sym tri
  · intro x y
    ring
  · intro x
    linarith
