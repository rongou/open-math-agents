import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R1

-- Step Erdos396.erdos_396.R6.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R6.H2.R1.H1.R1.H1.R1
-- H2 := a set A of smooth n < T/2 coprime to M has at most M times as many elements as the t < T with
-- M(t+1) - 1 - i smooth.
-- Proof: for n coprime to M pick d in [1, M] with M | d n + 1 + i (d = -(1+i)/n mod M); then
-- t = (d n + 1 + i)/M - 1 < T, M(t+1) - 1 - i = d n is smooth once M <= T^(1/s), and each t has at most
-- M preimages n (one per d).

open Finset Nat
open scoped Classical

namespace OMA.Y0E396b

lemma exists_mult (M n j : ℕ) (hM : 0 < M) (hn : n.Coprime M) :
    ∃ d, 0 < d ∧ d ≤ M ∧ M ∣ d * n + j := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let x : ZMod M := -(j : ZMod M) * (n : ZMod M)⁻¹
  have hinv : (n : ZMod M) * (n : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one n hn
  have hx : x * (n : ZMod M) + (j : ZMod M) = 0 := by
    have : x * (n : ZMod M) = -(j : ZMod M) * ((n : ZMod M) * (n : ZMod M)⁻¹) := by
      simp only [x]; ring
    rw [this, hinv]; ring
  by_cases h0 : x.val = 0
  · refine ⟨M, hM, le_rfl, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hx0 : x = 0 := (ZMod.val_eq_zero x).mp h0
    push_cast
    rw [ZMod.natCast_self]
    rw [hx0] at hx
    simpa using hx
  · refine ⟨x.val, by omega, (ZMod.val_lt x).le, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx

end OMA.Y0E396b

open OMA.Y0E396b in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R1.H2 := by
  intro M k s hM hs
  refine ⟨M ^ s + 2 * k + 2, fun T hT i hi A hA => ?_⟩
  have hy : M ≤ nthRoot s T := (le_nthRoot_iff (by omega)).mpr (by omega)
  have hex : ∀ n ∈ A, ∃ d, 0 < d ∧ d ≤ M ∧ M ∣ d * n + (1 + i) :=
    fun n hn => exists_mult M n (1 + i) hM (hA n hn).2.1
  choose! dd hd0 hdM hdv using hex
  let f : ℕ → ℕ := fun n => (dd n * n + (1 + i)) / M - 1
  have key : ∀ n ∈ A, M * (f n + 1) = dd n * n + (1 + i) := by
    intro n hn
    have hq := Nat.mul_div_cancel' (hdv n hn)
    have hq1 : 0 < (dd n * n + (1 + i)) / M := by
      rcases Nat.eq_zero_or_pos ((dd n * n + (1 + i)) / M) with h | h
      · rw [h] at hq; omega
      · exact h
    have e : f n + 1 = (dd n * n + (1 + i)) / M := by simp only [f]; omega
    rw [e, hq]
  have hmaps : ∀ n ∈ A, f n ∈ (range T).filter (fun t =>
      M * (t + 1) - 1 - i ∈ smoothNumbers (nthRoot s T + 1)) := by
    intro n hn
    obtain ⟨hnT, _, hsm⟩ := hA n hn
    have hk := key n hn
    rw [mem_filter, mem_range]
    constructor
    · have h1 : dd n * n ≤ M * n := Nat.mul_le_mul_right n (hdM n hn)
      have h2 : M * (n + 1) ≤ M * (T / 2) := Nat.mul_le_mul_left M (by omega)
      have h3 : T / 2 ≤ M * (T / 2) := Nat.le_mul_of_pos_left _ hM
      have h4 : M * (T / 2) * 2 ≤ M * T := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left M (Nat.div_mul_le_self T 2)
      have h5 : k + 1 ≤ T / 2 := by omega
      have h6 : M * (f n + 1) ≤ M * T := by
        have : M * (n + 1) = M * n + M := by ring
        omega
      have := Nat.le_of_mul_le_mul_left h6 hM
      omega
    · have e : M * (f n + 1) - 1 - i = dd n * n := by omega
      rw [e]
      exact Nat.mul_mem_smoothNumbers
        (Nat.mem_smoothNumbers_of_lt (hd0 n hn) (by have := hdM n hn; omega)) hsm
  calc A.card ≤ M * (A.image f).card := by
        refine Finset.card_le_mul_card_image A M ?_
        intro b _
        calc (A.filter fun a => f a = b).card ≤ (Finset.Icc 1 M).card := by
              refine Finset.card_le_card_of_injOn dd ?_ ?_
              · intro a ha
                have ha' := (mem_filter.mp ha).1
                simp only [Finset.coe_Icc, Set.mem_Icc]
                exact ⟨hd0 a ha', hdM a ha'⟩
              · intro a ha a' ha' hdd
                have h1 := mem_filter.mp ha
                have h2 := mem_filter.mp ha'
                have k1 := key a h1.1
                have k2 := key a' h2.1
                rw [h1.2] at k1
                rw [h2.2, ← hdd] at k2
                have : dd a * a = dd a * a' := by omega
                exact Nat.eq_of_mul_eq_mul_left (hd0 a h1.1) this
          _ = M := by simp
    _ ≤ M * ((range T).filter fun t =>
          M * (t + 1) - 1 - i ∈ smoothNumbers (nthRoot s T + 1)).card := by
        refine Nat.mul_le_mul_left M (Finset.card_le_card ?_)
        intro t ht
        obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
        exact hmaps n hn
