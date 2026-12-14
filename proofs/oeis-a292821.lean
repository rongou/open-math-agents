import OMAStatements.S_oeis_a292821
import Mathlib
open Finset Nat Real

namespace OMA.P_oeis_a292821

open OMA.S_oeis_a292821

/-- half weight of a set of indices: the sum of the numbers i + 1 -/
def h (s : Finset ℕ) : ℕ := ∑ i ∈ s, (i + 1)

/-- weight of a set of indices: the sum of the even numbers 2 i + 2 -/
def g (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2 * i + 2)

lemma g_eq (s : Finset ℕ) : g s = 2 * h s := by
  unfold g h
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

def Fib (n : ℕ) : Finset (Finset ℕ) := (range (n + 1)).powerset.filter (fun s => g s = n)

lemma mem_Fib (n : ℕ) (s : Finset ℕ) : s ∈ Fib n ↔ g s = n := by
  unfold Fib
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
  have h1 : 2 * i + 2 ≤ g s :=
    single_le_sum (f := fun i => 2 * i + 2) (fun _ _ => zero_le _) hi
  rw [mem_range]
  omega

lemma val_sum (s : Finset ℕ) : (s.image (fun i : ℕ => i + 1)).val.sum = h s := by
  have h1 : (s.image (fun i : ℕ => i + 1)).val.sum = ∑ x ∈ s.image (fun i : ℕ => i + 1), x := by
    rw [sum_eq_multiset_sum, Multiset.map_id']
  rw [h1, sum_image (fun x _ y _ hxy => by omega)]
  rfl

/-- sets of indices of weight 2 m correspond to partitions of m into distinct parts -/
lemma card_Fib_even (m : ℕ) : (Fib (2 * m)).card = (Nat.Partition.distincts m).card := by
  refine card_bij
    (fun s hs => (⟨(s.image (fun i : ℕ => i + 1)).val, fun {i} hi => ?_, ?_⟩ : m.Partition))
    ?_ ?_ ?_
  · obtain ⟨j, _, rfl⟩ := mem_image.1 (show i ∈ s.image (fun i : ℕ => i + 1) from hi)
    omega
  · rw [mem_Fib, g_eq] at hs
    rw [val_sum]
    omega
  · intro s hs
    unfold Nat.Partition.distincts
    rw [mem_filter]
    exact ⟨mem_univ _, nodup _⟩
  · intro s _ t _ hst
    have h1 : (s.image (fun i : ℕ => i + 1)).val = (t.image (fun i : ℕ => i + 1)).val :=
      congrArg Nat.Partition.parts hst
    exact image_injective (fun x y hxy => by omega) (val_inj.1 h1)
  · intro p hp
    unfold Nat.Partition.distincts at hp
    rw [mem_filter] at hp
    have hnd := hp.2
    set t : Finset ℕ := ⟨p.parts, hnd⟩ with ht
    have him : (t.image (fun x => x - 1)).image (fun i : ℕ => i + 1) = t := by
      rw [image_image]
      conv_rhs => rw [← image_id (s := t)]
      refine image_congr (fun x hx => ?_)
      have : 0 < x := p.parts_pos (show x ∈ p.parts from hx)
      simp only [Function.comp, id]
      omega
    have hsum : h (t.image (fun x => x - 1)) = m := by
      rw [← val_sum, him]
      exact p.parts_sum
    refine ⟨t.image (fun x => x - 1), ?_, ?_⟩
    · rw [mem_Fib, g_eq, hsum]
    · apply Nat.Partition.ext
      show ((t.image (fun x => x - 1)).image (fun i : ℕ => i + 1)).val = p.parts
      rw [him]

/-- partitions of 2 m into parts of the form 4 k + 2 correspond to partitions of m into odd parts -/
lemma card_a_even (m : ℕ) : a (2 * m) = (Nat.Partition.odds m).card := by
  unfold a
  symm
  refine card_bij
    (fun p hp => (⟨p.parts.map (fun x => 2 * x), fun {i} hi => ?_, ?_⟩ : (2 * m).Partition))
    ?_ ?_ ?_
  · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    have := p.parts_pos hj
    omega
  · rw [Multiset.sum_map_mul_left, Multiset.map_id', p.parts_sum]
  · intro p hp
    unfold Nat.Partition.odds Nat.Partition.restricted at hp
    rw [mem_filter] at hp
    rw [mem_filter]
    refine ⟨mem_univ _, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    have : ¬ Even j := hp.2 j hj
    rw [not_even_iff] at this
    omega
  · intro p _ r _ hpr
    have h1 : p.parts.map (fun x => 2 * x) = r.parts.map (fun x => 2 * x) :=
      congrArg Nat.Partition.parts hpr
    exact Nat.Partition.ext
      (Multiset.map_injective (fun x y hxy => by omega) h1)
  · intro p hp
    rw [mem_filter] at hp
    have hmod := hp.2
    have hback : (p.parts.map (fun x => x / 2)).map (fun x => 2 * x) = p.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      refine Multiset.map_congr rfl (fun x hx => ?_)
      have := hmod x hx
      simp only [Function.comp, id]
      omega
    have hsum : (p.parts.map (fun x => x / 2)).sum = m := by
      have h2 : ((p.parts.map (fun x => x / 2)).map (fun x => 2 * x)).sum = 2 * m := by
        rw [hback, p.parts_sum]
      rw [Multiset.sum_map_mul_left, Multiset.map_id'] at h2
      omega
    refine ⟨⟨p.parts.map (fun x => x / 2), fun {i} hi => ?_, hsum⟩, ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      have := hmod j hj
      omega
    · unfold Nat.Partition.odds Nat.Partition.restricted
      rw [mem_filter]
      refine ⟨mem_univ _, fun i hi => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      have := hmod j hj
      show ¬ Even (j / 2)
      rw [not_even_iff]
      omega
    · exact Nat.Partition.ext hback

lemma card_Fib (n : ℕ) : (Fib n).card = a n := by
  rcases even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [card_Fib_even, card_a_even, Nat.Partition.card_odds_eq_card_distincts]
  · have h1 : Fib (2 * m + 1) = ∅ := by
      refine eq_empty_of_forall_notMem (fun s hs => ?_)
      rw [mem_Fib, g_eq] at hs
      omega
    have h2 : a (2 * m + 1) = 0 := by
      unfold a
      rw [Finset.card_eq_zero]
      refine eq_empty_of_forall_notMem (fun p hp => ?_)
      rw [mem_filter] at hp
      have hd : 2 ∣ p.parts.sum := Multiset.dvd_sum (fun x hx => by
        have := hp.2 x hx
        omega)
      rw [p.parts_sum] at hd
      omega
    rw [h1, h2, Finset.card_empty]

theorem solution_aux : ∏' k : ℕ, (1 + Real.exp (-2 * Real.pi * ((k : ℝ) + 1))) =
    ∑' k : ℕ, (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi) := by
  set q : ℝ := Real.exp (-Real.pi) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← exp_zero, exp_lt_exp]
    linarith [pi_pos]
  have hpow : ∀ m : ℕ, Real.exp (-((m : ℝ) * Real.pi)) = q ^ m := fun m => by
    rw [hq, ← exp_nat_mul]
    ring_nf
  have hL : ∀ k : ℕ, Real.exp (-2 * Real.pi * ((k : ℝ) + 1)) = q ^ (2 * k + 2) := fun k => by
    rw [← hpow]
    push_cast
    ring_nf
  have hR : ∀ k : ℕ, (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi) = (a k : ℝ) * q ^ k := fun k => by
    rw [← hpow, exp_neg, div_eq_mul_inv]
  simp_rw [hL, hR]
  have hsf : Summable (fun k : ℕ => q ^ (2 * k + 2)) := by
    have h2 : Summable (fun k : ℕ => (q ^ 2) ^ k * q ^ 2) :=
      (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_right (q ^ 2)
    refine h2.congr (fun k => ?_)
    ring
  have hS : Summable (fun s : Finset ℕ => ∏ i ∈ s, q ^ (2 * i + 2)) :=
    summable_finsetProd_of_summable_nonneg (fun i => by positivity) hsf
  rw [tprod_one_add hS]
  have hfib := hS.hasSum.tsum_fiberwise g
  refine (hfib.tsum_eq.symm.trans (tsum_congr (fun n => ?_)))
  have hset : g ⁻¹' {n} = (↑(Fib n) : Set (Finset ℕ)) := by
    ext s
    simp [mem_Fib]
  rw [hset, tsum_subtype' (Fib n) (fun s : Finset ℕ => ∏ i ∈ s, q ^ (2 * i + 2))]
  rw [← card_Fib, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun s hs => ?_)
  rw [prod_pow_eq_pow_sum]
  rw [mem_Fib] at hs
  rw [← hs]
  rfl

end OMA.P_oeis_a292821

theorem OMA.solution : type_of% @OMA.S_oeis_a292821.main := OMA.P_oeis_a292821.solution_aux
