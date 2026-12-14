import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2
import Mathlib

-- Step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R2.H2: hypothesis H2 of reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R2
-- Credit: @ehsanmok
-- Proof: write C(q+j+1) = eps_j * S_j with S_j = <translate_j of a|[1,N], shifted a>; Cauchy-Schwarz over
-- r < N+K gives (sum)^2 <= (N+K) * sum_{j,j'} |G j j'|, where G j j' is a correlation cut short by |j-j'| terms,
-- so |G j j'| <= C(|j-j'|) + |j-j'| (and G j j <= N); finally sum_{j,j'} |j-j'| <= K^3/2 and N+K <= 2N.
open Finset

namespace ChowlaH2

lemma icc_shift (f : ℕ → ℝ) (H : ℕ) :
    (∑ h ∈ Icc 1 H, f h) = ∑ j ∈ range H, f (j+1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have eqset : Icc 1 (H+1) = insert (H+1) (Icc 1 H) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have absent : H+1 ∉ Icc 1 H := by simp
    rw [eqset,sum_insert absent,sum_range_succ,ih]
    ac_rfl

def w (α : ℕ → ℝ) (N j r : ℕ) : ℝ := if j ≤ r ∧ r < j + N then α (r - j) else 0

lemma sum_w_mul (α g : ℕ → ℝ) (N L j : ℕ) (hL : j + N ≤ L) :
    (∑ r ∈ range L, w α N j r * g r) = ∑ k ∈ range N, α k * g (j + k) := by
  have h1 : (∑ r ∈ range L, w α N j r * g r) = ∑ r ∈ Ico j (j+N), α (r - j) * g r := by
    rw [← sum_filter_add_sum_filter_not (range L) (fun r => j ≤ r ∧ r < j + N)]
    have h0 : ∑ r ∈ (range L).filter (fun r => ¬ (j ≤ r ∧ r < j + N)), w α N j r * g r = 0 := by
      apply sum_eq_zero
      intro r hr
      simp only [mem_filter] at hr
      simp [w, hr.2]
    rw [h0, add_zero]
    have hs : (range L).filter (fun r => j ≤ r ∧ r < j + N) = Ico j (j+N) := by
      ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hs]
    apply sum_congr rfl
    intro r hr
    simp only [mem_Ico] at hr
    simp [w, hr]
  rw [h1, sum_Ico_eq_sum_range]
  simp

lemma sum_ww (α : ℕ → ℝ) (N L j d : ℕ) (hL : j + d + N ≤ L) :
    (∑ r ∈ range L, w α N j r * w α N (j+d) r) = ∑ k ∈ range (N - d), α k * α (k + d) := by
  have h1 : (∑ r ∈ range L, w α N j r * w α N (j+d) r)
      = ∑ r ∈ Ico (j+d) (j+N), α (r - (j+d)) * α ((r - (j+d)) + d) := by
    rw [← sum_filter_add_sum_filter_not (range L) (fun r => j + d ≤ r ∧ r < j + N)]
    have h0 : ∑ r ∈ (range L).filter (fun r => ¬ (j + d ≤ r ∧ r < j + N)),
        w α N j r * w α N (j+d) r = 0 := by
      apply sum_eq_zero
      intro r hr
      simp only [mem_filter] at hr
      obtain ⟨_, hr2⟩ := hr
      unfold w
      split_ifs with h2 h3 <;> first | (exfalso; omega) | simp
    rw [h0, add_zero]
    have hs : (range L).filter (fun r => j + d ≤ r ∧ r < j + N) = Ico (j+d) (j+N) := by
      ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hs]
    apply sum_congr rfl
    intro r hr
    simp only [mem_Ico] at hr
    unfold w
    rw [if_pos (by omega), if_pos (by omega), mul_comm]
    congr 2
    omega
  rw [h1, sum_Ico_eq_sum_range]
  rw [show j + N - (j + d) = N - d by omega]
  apply sum_congr rfl
  intro k _
  rw [show j + d + k - (j + d) = k by omega]

lemma abs_sum_le_card (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ k, |f k| ≤ 1) :
    |∑ k ∈ s, f k| ≤ s.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h k).trans ?_)
  simp

lemma G_bound (α : ℕ → ℝ) (hα : ∀ k, |α k| ≤ 1) (N L j d : ℕ) (hL : j + d + N ≤ L) :
    |∑ r ∈ range L, w α N j r * w α N (j+d) r| ≤ |∑ k ∈ range N, α k * α (k + d)| + d ∧
    |∑ r ∈ range L, w α N j r * w α N (j+d) r| ≤ N := by
  have hp : ∀ k, |α k * α (k + d)| ≤ 1 := by
    intro k
    rw [abs_mul]
    exact mul_le_one₀ (hα k) (abs_nonneg _) (hα _)
  rw [sum_ww α N L j d hL]
  constructor
  · have hsplit := sum_range_add_sum_Ico (fun k => α k * α (k + d)) (Nat.sub_le N d)
    have hrest := abs_sum_le_card (Ico (N - d) N) (fun k => α k * α (k + d)) hp
    rw [Nat.card_Ico] at hrest
    have hc : ((N - (N - d) : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : N - (N - d) ≤ d)
    have heq : (∑ k ∈ range (N - d), α k * α (k + d))
        = (∑ k ∈ range N, α k * α (k + d)) - ∑ k ∈ Ico (N - d) N, α k * α (k + d) := by
      rw [← hsplit]; ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  · refine (abs_sum_le_card _ _ hp).trans ?_
    simp

lemma tri_sum (K : ℕ) : (∑ j ∈ range K, ((K : ℝ) - j)) = (K : ℝ) * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have : (∑ j ∈ range K, (((K+1 : ℕ) : ℝ) - j)) = (∑ j ∈ range K, ((K : ℝ) - j)) + K := by
      push_cast
      rw [show (∑ j ∈ range K, ((K : ℝ) + 1 - j)) = ∑ j ∈ range K, (((K : ℝ) - j) + 1) by
        apply sum_congr rfl; intro j _; ring]
      rw [sum_add_distrib]
      simp
    rw [this, ih]
    push_cast
    ring

lemma dist_sum (K : ℕ) :
    (∑ j ∈ range K, ∑ j' ∈ range K, |(j : ℝ) - j'|) ≤ (K : ℝ)^3 / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ]
    have e1 : (∑ x ∈ range K, |(x : ℝ) - K|) = (K : ℝ) * (K + 1) / 2 := by
      rw [← tri_sum K]
      apply sum_congr rfl
      intro x hx
      simp only [mem_range] at hx
      have : (x : ℝ) < K := by exact_mod_cast hx
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have e2 : (∑ x ∈ range K, |(K : ℝ) - x|) = (K : ℝ) * (K + 1) / 2 := by
      rw [← tri_sum K]
      apply sum_congr rfl
      intro x hx
      simp only [mem_range] at hx
      have : (x : ℝ) < K := by exact_mod_cast hx
      rw [abs_of_nonneg (by linarith)]
    rw [sum_add_distrib, e1, e2]
    simp only [sub_self, abs_zero, add_zero]
    have hK : (0 : ℝ) ≤ K := by positivity
    push_cast
    nlinarith


theorem main_ineq : ∀ a : ℕ → ℝ, (∀ n, |a n| ≤ 1) → ∀ K N q : ℕ, 0 < K → q+K ≤ N →
    let C (h : ℕ) := |∑ n ∈ Icc 1 N, a n * a (n+h)|
    (∑ j ∈ range K, C (q+j+1))^2 ≤
      2*(K : ℝ)*(N : ℝ)^2 + 4*(K : ℝ)*N*(∑ j ∈ range K, C (j+1)) + (K : ℝ)^3*N := by
  intro a ha K N q hK hqK C
  set α : ℕ → ℝ := fun p => a (p+1) with hαdef
  have hα : ∀ k, |α k| ≤ 1 := fun k => ha (k+1)
  set L := N + K with hLdef
  have hC : ∀ h, C h = |∑ k ∈ range N, α k * α (k + h)| := by
    intro h
    show |∑ n ∈ Icc 1 N, a n * a (n+h)| = _
    rw [icc_shift (fun n => a n * a (n+h)) N]
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [hαdef]
    rw [show k + 1 + h = k + h + 1 by omega]
  set c : ℕ → ℝ := fun d => |∑ k ∈ range N, α k * α (k + d)| with hcdef
  set S : ℕ → ℝ := fun j => ∑ k ∈ range N, α k * α (k + (q+j+1)) with hSdef
  set ε : ℕ → ℝ := fun j => if 0 ≤ S j then 1 else -1 with hεdef
  have hεS : ∀ j, ε j * S j = |S j| := by
    intro j
    simp only [hεdef]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hεabs : ∀ j, |ε j| = 1 := by
    intro j; simp only [hεdef]; split_ifs <;> simp
  set V : ℕ → ℝ := fun r => α (r + q + 1) with hVdef
  set U : ℕ → ℝ := fun r => ∑ j ∈ range K, ε j * w α N j r with hUdef
  have hA : ∀ j ∈ range K, S j = ∑ r ∈ range L, w α N j r * V r := by
    intro j hj
    simp only [mem_range] at hj
    rw [sum_w_mul α V N L j (by omega)]
    simp only [hSdef, hVdef]
    apply sum_congr rfl
    intro k _
    rw [show k + (q + j + 1) = j + k + q + 1 by omega]
  have hB : (∑ j ∈ range K, C (q+j+1)) = ∑ r ∈ range L, V r * U r := by
    calc (∑ j ∈ range K, C (q+j+1)) = ∑ j ∈ range K, ε j * S j := by
          apply sum_congr rfl; intro j _; rw [hεS, hC]
      _ = ∑ j ∈ range K, ∑ r ∈ range L, ε j * (w α N j r * V r) := by
          apply sum_congr rfl; intro j hj; rw [hA j hj, mul_sum]
      _ = ∑ r ∈ range L, ∑ j ∈ range K, ε j * (w α N j r * V r) := sum_comm
      _ = ∑ r ∈ range L, V r * U r := by
          apply sum_congr rfl; intro r _; simp only [hUdef]; rw [mul_sum]
          apply sum_congr rfl; intro j _; ring
  have hV2 : (∑ r ∈ range L, V r ^ 2) ≤ L := by
    have : ∀ r ∈ range L, V r ^ 2 ≤ 1 := by
      intro r _
      have h1 := abs_le.mp (hα (r + q + 1))
      simp only [hVdef]; nlinarith [h1.1, h1.2]
    refine (sum_le_sum this).trans ?_
    simp
  have hCS := sum_mul_sq_le_sq_mul_sq (range L) V U
  set G : ℕ → ℕ → ℝ := fun j j' => ∑ r ∈ range L, w α N j r * w α N j' r with hGdef
  have hD : (∑ r ∈ range L, U r ^ 2) ≤ ∑ j ∈ range K, ∑ j' ∈ range K, |G j j'| := by
    have heq : (∑ r ∈ range L, U r ^ 2) = ∑ j ∈ range K, ∑ j' ∈ range K, ε j * ε j' * G j j' := by
      calc (∑ r ∈ range L, U r ^ 2)
          = ∑ r ∈ range L, ∑ j ∈ range K, ∑ j' ∈ range K, ε j * ε j' * (w α N j r * w α N j' r) := by
            apply sum_congr rfl; intro r _
            simp only [hUdef]; rw [sq, sum_mul_sum]
            apply sum_congr rfl; intro j _; apply sum_congr rfl; intro j' _; ring
        _ = ∑ j ∈ range K, ∑ r ∈ range L, ∑ j' ∈ range K, ε j * ε j' * (w α N j r * w α N j' r) := sum_comm
        _ = ∑ j ∈ range K, ∑ j' ∈ range K, ∑ r ∈ range L, ε j * ε j' * (w α N j r * w α N j' r) := by
            apply sum_congr rfl; intro j _; exact sum_comm
        _ = _ := by
            apply sum_congr rfl; intro j _; apply sum_congr rfl; intro j' _
            simp only [hGdef]; rw [mul_sum]
    rw [heq]
    apply sum_le_sum; intro j _; apply sum_le_sum; intro j' _
    calc ε j * ε j' * G j j' ≤ |ε j * ε j' * G j j'| := le_abs_self _
      _ = |G j j'| := by rw [abs_mul, abs_mul, hεabs, hεabs]; ring
  set T : ℝ := ∑ i ∈ range K, c (i+1) with hTdef
  have hcnn : ∀ d, 0 ≤ c d := fun d => abs_nonneg _
  have hE : ∀ j ∈ range K, (∑ j' ∈ range K, |G j j'|) ≤ N + 2 * T + ∑ j' ∈ range K, |(j:ℝ) - j'| := by
    intro j hj
    simp only [mem_range] at hj
    have hpt : ∀ j' ∈ range K, |G j j'| ≤ (if j' < j then c (j - j') else 0)
        + (if j' = j then (N:ℝ) else 0) + (if j < j' then c (j' - j) else 0) + |(j:ℝ) - j'| := by
      intro j' hj'
      simp only [mem_range] at hj'
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · obtain ⟨d, rfl⟩ : ∃ d, j = j' + d := ⟨j - j', by omega⟩
        have hsym : G (j' + d) j' = G j' (j' + d) := by
          simp only [hGdef]; apply sum_congr rfl; intro r _; ring
        have hb := (G_bound α hα N L j' d (by omega)).1
        rw [if_pos hlt, if_neg (by omega), if_neg (by omega), hsym]
        rw [show j' + d - j' = d by omega]
        have : |((j' + d : ℕ) : ℝ) - j'| = d := by
          push_cast; rw [show (j':ℝ) + d - j' = d by ring]; exact abs_of_nonneg (by positivity)
        rw [this]; simp only [hGdef, hcdef]; linarith
      · subst heq
        have hb := (G_bound α hα N L j' 0 (by omega)).2
        rw [add_zero] at hb
        rw [if_neg (lt_irrefl _), if_pos rfl]
        simp only [hGdef, sub_self, abs_zero]; linarith
      · obtain ⟨d, rfl⟩ : ∃ d, j' = j + d := ⟨j' - j, by omega⟩
        have hb := (G_bound α hα N L j d (by omega)).1
        rw [if_neg (by omega), if_neg (by omega), if_pos hgt]
        rw [show j + d - j = d by omega]
        have : |(j : ℝ) - ((j + d : ℕ) : ℝ)| = d := by
          push_cast; rw [show (j:ℝ) - (j + d) = -d by ring, abs_neg]; exact abs_of_nonneg (by positivity)
        rw [this]; simp only [hGdef, hcdef]; linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have hP : (∑ j' ∈ range K, if j' < j then c (j - j') else 0) ≤ T := by
      rw [← sum_filter]
      have hs : (range K).filter (fun j' => j' < j) = range j := by
        ext x; simp only [mem_filter, mem_range]; omega
      rw [hs]
      have hr : (∑ j' ∈ range j, c (j - j')) = ∑ i ∈ range j, c (i+1) := by
        rw [← sum_range_reflect (fun i => c (i+1)) j]
        apply sum_congr rfl; intro x hx; simp only [mem_range] at hx
        rw [show j - 1 - x + 1 = j - x by omega]
      rw [hr]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hj.le) (fun i _ _ => hcnn _)
    have hR : (∑ j' ∈ range K, if j < j' then c (j' - j) else 0) ≤ T := by
      rw [← sum_filter]
      have hs : (range K).filter (fun j' => j < j') = Ico (j+1) K := by
        ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [hs, sum_Ico_eq_sum_range]
      have hr : (∑ k ∈ range (K - (j+1)), c (j + 1 + k - j)) = ∑ k ∈ range (K - (j+1)), c (k+1) := by
        apply sum_congr rfl; intro x _; rw [show j + 1 + x - j = x + 1 by omega]
      rw [hr]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hcnn _)
    have hQ : (∑ j' ∈ range K, if j' = j then (N:ℝ) else 0) = N := by
      rw [sum_ite_eq']; simp [hj]
    linarith
  have hF := dist_sum K
  have hsumE : (∑ j ∈ range K, ∑ j' ∈ range K, |G j j'|) ≤ K * (N + 2*T) + (K:ℝ)^3/2 := by
    refine (sum_le_sum hE).trans ?_
    rw [sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    linarith
  have hT : T = ∑ j ∈ range K, C (j+1) := by
    simp only [hTdef]; apply sum_congr rfl; intro i _; rw [hC]
  rw [hB, ← hT]
  have hU0 : 0 ≤ ∑ r ∈ range L, U r ^ 2 := sum_nonneg (fun r _ => sq_nonneg _)
  have hT0 : 0 ≤ T := sum_nonneg (fun i _ => hcnn _)
  have hLr : (L : ℝ) ≤ 2 * N := by
    simp only [hLdef]; push_cast; exact_mod_cast (by omega : N + K ≤ 2 * N)
  have hK0 : (0:ℝ) ≤ K := by positivity
  have hN0 : (0:ℝ) ≤ N := by positivity
  have hUb := hD.trans hsumE
  calc (∑ r ∈ range L, V r * U r)^2 ≤ (∑ r ∈ range L, V r ^ 2) * ∑ r ∈ range L, U r ^ 2 := hCS
    _ ≤ (2 * N) * (K * (N + 2*T) + (K:ℝ)^3/2) := by
        apply mul_le_mul (hV2.trans hLr) hUb hU0 (by positivity)
    _ = _ := by ring

end ChowlaH2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2.H2 :=
  ChowlaH2.main_ineq
