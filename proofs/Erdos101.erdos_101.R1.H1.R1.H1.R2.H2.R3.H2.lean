import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3
open Finset Nat

open EuclideanGeometry
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3.H2 := by
  intro s n hs T V hVT hT G hd hG
  let deg (p : ℝ²) := (G.filter (fun L => p ∈ L)).card
  let H := V.filter (fun p => n ≤ s * deg p)
  let cold := V.filter (fun p => ¬ n ≤ s * deg p)
  let K := G.filter (fun L => ∃ p ∈ H, p ∈ L)
  let D := G.filter (fun L => ¬ ∃ p ∈ H, p ∈ L)
  have vc := (card_le_card hVT).trans hT
  have inc : 3*G.card ≤ ∑ p ∈ V, deg p := by
    rw [show (∑ p ∈ V, deg p) = ∑ L ∈ G, (V.filter (fun p => p ∈ L)).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)]
    simpa [mul_comm] using sum_le_sum (s:=G) (fun L h => (hG L h).2)
  have csum : s*(∑ p ∈ cold, deg p) ≤ n^2 := by
    rw [mul_sum]
    calc _ ≤ ∑ _p ∈ cold, n := sum_le_sum fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le
         _ ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n ((Finset.card_filter_le ..).trans vc)
  have hsum : (∑ p ∈ H, deg p) ≤ H.card * n := by
    apply (sum_le_sum (g:=fun _ => n) _).trans_eq (by simp)
    intro p hp
    have bound := OMA.R_Erdos101_erdos_101_R1.pencil_bound (fun L h => (hG L h).1)
      (hVT (mem_filter.mp hp).1)
    change (G.filter (fun L => p ∈ L)).card ≤ n
    omega
  have parts : (∑ p ∈ H, deg p) + (∑ p ∈ cold, deg p) = ∑ p ∈ V, deg p :=
    sum_filter_add_sum_filter_not ..
  have hot : 2*n ≤ s*H.card := by
    by_cases hn : n = 0
    · simp [hn]
    have h : 3*n^2 ≤ s*(∑ p ∈ H, deg p) + s*(∑ p ∈ cold, deg p) := by
      rw [← mul_add,parts]
      calc _ ≤ 3*(s*G.card) := mul_le_mul_left 3 hd
           _ = s*(3*G.card) := by ring
           _ ≤ _ := mul_le_mul_left _ inc
    have hmul : (2*n)*n ≤ (s*H.card)*n := by nlinarith only [h,csum,mul_le_mul_left s hsum]
    exact le_of_mul_le_mul_right hmul (pos_of_ne_zero hn)
  have dinc : 3 * D.card ≤ ∑ p ∈ cold, deg p := by
    have row (L : AffineSubspace ℝ ℝ²) (hL : L ∈ D) : 3 ≤ (cold.filter (fun p => p ∈ L)).card := by
      obtain ⟨hl,none⟩ := mem_filter.mp hL
      apply ((hG L hl).2).trans (card_le_card ?_)
      intro p hp
      obtain ⟨hv,hit⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,fun hh => none ⟨p,mem_filter.mpr ⟨hv,hh⟩,hit⟩⟩,hit⟩
    calc _ ≤ ∑ L ∈ D, (cold.filter (fun p => p ∈ L)).card := by
               simpa [mul_comm] using sum_le_sum row
         _ = ∑ p ∈ cold, (D.filter (fun L => p ∈ L)).card :=
               sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
         _ ≤ _ := sum_le_sum fun p _ => card_le_card
               (fun L h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  refine ⟨H,filter_subset ..,K,filter_subset ..,hot,?_,
    fun p h => (mem_filter.mp h).2,fun L h => (mem_filter.mp h).2⟩
  have total : K.card + D.card = G.card := card_filter_add_card_filter_not ..
  have t := congrArg (fun a : ℕ => s*a) total
  nlinarith only [t,hd,csum,mul_le_mul_left s dinc]
