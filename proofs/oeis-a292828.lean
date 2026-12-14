import OMAStatements.S_oeis_a292828
import Mathlib
open Finset Real

namespace OMA.P_oeis_a292828

open OMA.S_oeis_a292828

/-- weight of a set of indices: the sum of the odd numbers 2 i + 1 -/
def g (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2 * i + 1)

def Fib (n : ℕ) : Finset (Finset ℕ) := (range (n + 1)).powerset.filter (fun s => g s = n)

lemma mem_Fib (n : ℕ) (s : Finset ℕ) : s ∈ Fib n ↔ g s = n := by
  unfold Fib
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
  have h1 : 2 * i + 1 ≤ g s :=
    single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hi
  rw [mem_range]
  omega

lemma inj_odd : Function.Injective (fun i : ℕ => 2 * i + 1) := fun x y h => by
  simp only at h
  omega

lemma sum_image_odd (s : Finset ℕ) : ∑ x ∈ s.image (fun i : ℕ => 2 * i + 1), x = g s := by
  rw [sum_image (fun x _ y _ h => inj_odd h)]
  rfl

lemma card_Fib (n : ℕ) : (Fib n).card = a n := by
  unfold a
  refine card_bij (fun s _ => s.image (fun i : ℕ => 2 * i + 1)) ?_ ?_ ?_
  · intro s hs
    rw [mem_Fib] at hs
    rw [mem_filter, mem_powerset]
    refine ⟨fun x hx => ?_, fun x hx => ?_, by rw [sum_image_odd, hs]⟩
    · have h1 : x ≤ ∑ y ∈ s.image (fun i : ℕ => 2 * i + 1), y :=
        single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      rw [sum_image_odd, hs] at h1
      rw [mem_range]
      omega
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
      exact ⟨i, rfl⟩
  · intro s _ t _ h
    exact image_injective inj_odd h
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨_, hodd, hsum⟩ := ht
    have him : (t.image (fun x => x / 2)).image (fun i : ℕ => 2 * i + 1) = t := by
      rw [image_image]
      conv_rhs => rw [← image_id (s := t)]
      refine Finset.image_congr (fun x hx => ?_)
      obtain ⟨m, rfl⟩ := hodd x hx
      simp only [Function.comp, id]
      omega
    refine ⟨t.image (fun x => x / 2), ?_, him⟩
    rw [mem_Fib, ← sum_image_odd, him, hsum]

theorem solution_aux : ∏' k : ℕ, (1 + Real.exp (-Real.pi * (2 * ((k : ℝ) + 1) - 1))) =
    ∑' k : ℕ, (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi) := by
  set q : ℝ := Real.exp (-Real.pi) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← exp_zero, exp_lt_exp]
    linarith [pi_pos]
  have hpow : ∀ m : ℕ, Real.exp (-((m : ℝ) * Real.pi)) = q ^ m := fun m => by
    rw [hq, ← exp_nat_mul]
    ring_nf
  have hL : ∀ k : ℕ, Real.exp (-Real.pi * (2 * ((k : ℝ) + 1) - 1)) = q ^ (2 * k + 1) := fun k => by
    rw [← hpow]
    push_cast
    ring_nf
  have hR : ∀ k : ℕ, (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi) = (a k : ℝ) * q ^ k := fun k => by
    rw [← hpow, exp_neg, div_eq_mul_inv]
  simp_rw [hL, hR]
  have hsf : Summable (fun k : ℕ => q ^ (2 * k + 1)) := by
    have h2 : Summable (fun k : ℕ => (q ^ 2) ^ k * q) :=
      (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_right q
    refine h2.congr (fun k => ?_)
    ring
  have hS : Summable (fun s : Finset ℕ => ∏ i ∈ s, q ^ (2 * i + 1)) :=
    summable_finsetProd_of_summable_nonneg (fun i => by positivity) hsf
  rw [tprod_one_add hS]
  have hfib := hS.hasSum.tsum_fiberwise g
  refine (hfib.tsum_eq.symm.trans (tsum_congr (fun n => ?_)))
  have hset : g ⁻¹' {n} = (↑(Fib n) : Set (Finset ℕ)) := by
    ext s
    simp [mem_Fib]
  rw [hset, tsum_subtype' (Fib n) (fun s : Finset ℕ => ∏ i ∈ s, q ^ (2 * i + 1))]
  rw [← card_Fib, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun s hs => ?_)
  rw [prod_pow_eq_pow_sum]
  rw [mem_Fib] at hs
  rw [← hs]
  rfl

end OMA.P_oeis_a292828

theorem OMA.solution : type_of% @OMA.S_oeis_a292828.main := OMA.P_oeis_a292828.solution_aux
