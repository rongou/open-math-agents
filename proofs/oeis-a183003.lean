import OMAStatements.S_oeis_a183003
import Mathlib
open Finset
open OMA.S_oeis_a183003

lemma stepA (k : ℕ) (hk : 1 ≤ k) :
    A072670 (k - 1) = ((k.divisors.filter (fun d => d * d ≤ k)).filter (2 ≤ ·)).card := by
  unfold A072670
  refine card_bij' (fun p _ => p.1 + 1) (fun d _ => (d - 1, k / d - 1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp at hp
    simp only [mem_filter, Nat.mem_divisors]
    have hk' : k = (p.1 + 1) * (p.2 + 1) := by ring_nf; omega
    refine ⟨⟨⟨⟨p.2 + 1, hk'⟩, by omega⟩, ?_⟩, by omega⟩
    rw [hk']; gcongr <;> omega
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨⟨e, he⟩, _⟩, h⟩, h2⟩ := hd
    have hd0 : 0 < d := by omega
    have hde : d ≤ e := by
      rw [he] at h; exact Nat.le_of_mul_le_mul_left h hd0
    rw [he, Nat.mul_div_cancel_left _ hd0]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [mem_filter, mem_product, mem_Icc, Nat.add_sub_cancel]
    have hx : (d' + 1) * (e' + 1) = d' * e' + d' + e' + 1 := by ring
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> omega
  · intro p hp
    simp at hp
    have hk' : k = (p.1 + 1) * (p.2 + 1) := by ring_nf; omega
    simp [hk']
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only
    omega

lemma stepB (k : ℕ) (hk : 1 ≤ k) :
    k.divisors.card + k.divisors.card % 2 - 2
      = 2 * ((k.divisors.filter (fun d => d * d ≤ k)).filter (2 ≤ ·)).card := by
  set s := k.divisors with hs
  have h0 : k ≠ 0 := by omega
  have h1 := card_filter_add_card_filter_not (s := s) (fun d => d * d ≤ k)
  have hL : s.filter (fun d => d * d ≤ k) = s.filter (fun d => d * d < k) ∪ s.filter (fun d => d * d = k) := by
    rw [← filter_or]; apply filter_congr; intro x _; omega
  have hdj : Disjoint (s.filter (fun d => d * d < k)) (s.filter (fun d => d * d = k)) := by
    rw [disjoint_filter]; intro x _ h; omega
  have h2 := card_union_of_disjoint hdj
  rw [← hL] at h2
  have hB : (s.filter (fun d => d * d = k)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact Nat.mul_self_inj.mp (hx.2.trans hy.2.symm)
  have hG : (s.filter (fun d => ¬ d * d ≤ k)).card = (s.filter (fun d => d * d < k)).card := by
    refine card_bij' (fun d _ => k / d) (fun d _ => k / d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [hs, mem_filter, Nat.mem_divisors, not_le] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, _⟩, h⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      rw [he, Nat.mul_div_cancel_left _ hd0]
      refine ⟨⟨⟨d, by ring⟩, by omega⟩, ?_⟩
      rw [he] at h
      have hlt : e < d := lt_of_mul_lt_mul_left h hd0.le
      exact Nat.mul_lt_mul_of_pos_right hlt (by rcases e with _ | e; simp at he; omega; omega)
    · intro d hd
      simp only [hs, mem_filter, Nat.mem_divisors, not_le] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, _⟩, h⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      rw [he, Nat.mul_div_cancel_left _ hd0]
      refine ⟨⟨⟨d, by ring⟩, by omega⟩, ?_⟩
      rw [he] at h
      have hlt : d < e := lt_of_mul_lt_mul_left h hd0.le
      exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
    all_goals (intro d hd; simp only [hs, mem_filter, Nat.mem_divisors] at hd; exact Nat.div_div_self hd.1.1 h0)
  have h3 := card_filter_add_card_filter_not
    (s := s.filter (fun d => d * d ≤ k)) (2 ≤ ·)
  have hO : ((s.filter (fun d => d * d ≤ k)).filter (¬ 2 ≤ ·)).card = 1 := by
    rw [card_eq_one]
    refine ⟨1, ?_⟩
    ext x
    simp only [hs, mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, _⟩, h⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx; omega
      omega
    · rintro rfl; exact ⟨⟨⟨one_dvd _, h0⟩, by omega⟩, by omega⟩
  omega

lemma key (k : ℕ) (hk : 1 ≤ k) : A161840 k = 2 * A072670 (k - 1) := by
  rw [stepA k hk, A161840, stepB k hk]

lemma sumeq (n : ℕ) : A183002 n = 2 * ∑ m ∈ Finset.range n, A072670 m := by
  induction n with
  | zero => simp [A183002]
  | succ n ih =>
    unfold A183002 at ih ⊢
    rw [sum_Icc_succ_top (by omega), ih, key (n + 1) (by omega), sum_range_succ]
    simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a183003.main := by
  intro n _
  simp [a, sumeq]
