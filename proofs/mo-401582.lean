import OMAStatements.S_mo_401582
import Mathlib

open scoped BigOperators
open OMA.S_mo_401582

private lemma uniq (s : Finset ℝ) (w : ℝ → ℝ)
    (H : ∀ n < s.card, ∑ r ∈ s, w r * r^n = 0) : ∀ r ∈ s, w r = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert x s hx ih =>
    have aux (n : ℕ) (hn : n < s.card) : ∑ r ∈ s, (w r * (r-x)) * r^n = 0 := by
      have h1 := H (n+1) (by simp [hx]; omega)
      have h0 := H n (by simp [hx]; omega)
      simp only [Finset.sum_insert hx, pow_succ] at h1
      simp only [Finset.sum_insert hx] at h0
      simp_rw [show ∀ r : ℝ, (w r * (r-x)) * r^n = w r * (r^n*r) - w r * r^n * x by intro r; ring]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination h1 - x*h0
    have hs (r : ℝ) (hr : r ∈ s) : w r = 0 := by
      have hz := ih _ aux r hr
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (fun e => hx (e ▸ hr)))
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · have hz := H 0 (by simp [hx])
      simpa [hx, Finset.sum_eq_zero (fun r hr => hs r hr)] using hz
    · exact hs r hr

private lemma oddid (a : ℝ →₀ ℝ) (h : ℝ) (hh : h ≠ 0) (k : ℕ) :
    moment a (2*k+1) = moment a (2*k) - quadraticValue a h k * h := by
  unfold moment quadraticValue Finsupp.sum
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_contra h_c; push_neg at h_c
  grind

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  classical
  intro h d a b hh ha hb H
  let s := a.support ∪ b.support
  have bound : s.card ≤ 2*d := by
    have := Finset.card_union_le a.support b.support
    dsimp [s]; omega
  have rep (c : ℝ →₀ ℝ) (hc : c.support ⊆ s) (n : ℕ) : moment c n = ∑ r ∈ s, c r * r^n := by
    apply Finset.sum_subset hc
    intro r hr hn
    simp [Finsupp.notMem_support_iff.mp hn]
  have hz (n : ℕ) (hn : n < s.card) : ∑ r ∈ s, (a r - b r) * r^n = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← rep a Finset.subset_union_left, ← rep b Finset.subset_union_right, sub_eq_zero]
    have he := H (n/2) (by omega)
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e | e
    · simpa only [← e] using he.1
    · have q := oddid a h hh (n/2)
      rw [he.1, he.2, ← oddid b h hh, ← e] at q
      simpa only [← e] using q
  ext r
  by_cases hr : r ∈ s
  · exact sub_eq_zero.mp (uniq s _ hz r hr)
  · simp [s] at hr
    simp [hr.1, hr.2]
