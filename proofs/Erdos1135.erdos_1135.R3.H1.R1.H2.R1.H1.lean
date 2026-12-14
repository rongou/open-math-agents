import OMAReductions.R_Erdos1135_erdos_1135_R3_H1_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos1135_erdos_1135_R3_H1_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos1135_erdos_1135_R1_H1_R3_H2_R1.H1,
-- solved in proofs/Erdos1135.erdos_1135.R1.H1.R3.H2.R1.H1.lean (LTS 7048acc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7048accf4ce243b4bacbf4efdc0cdec275e8b436/proofs/Erdos1135.erdos_1135.R1.H1.R3.H2.R1.H1.lean (via LTS Wiki)

-- Credit: @aaddbda
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1135.erdos_1135.R2.H1.R3.H1.lean (via LTS Wiki)

open Finset
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
private lemma halve {a b m : ℕ} (h : a ≡ b [MOD 2 * m]) :
    a / 2 ≡ b / 2 [MOD m] := by
  unfold Nat.ModEq at *
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun x : ℕ => x / 2) h
private lemma step_congr {a b m : ℕ} (h : a ≡ b [MOD 2 * m]) :
    step a ≡ step b [MOD m] := by
  have hp : a % 2 = b % 2 := h.of_dvd ⟨m, rfl⟩
  unfold step
  rw [hp]
  split
  · exact halve h
  · exact halve ((h.mul_left 3).add (Nat.ModEq.refl 1))
private lemma parity_congr (i a b : ℕ) (h : a ≡ b [MOD 2 ^ (i + 1)]) :
    step^[i] a % 2 = step^[i] b % 2 := by
  induction i generalizing a b with
  | zero => exact h
  | succ i ih =>
    simp only [Function.iterate_succ_apply]
    apply ih
    apply step_congr
    simpa only [pow_succ'] using h
private def countOdd (n k : ℕ) := ((range k).filter fun i => step^[i] n % 2 = 1).card
private def vals0 : List ℕ := [191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma cert0 : (vals0.all fun r => decide (∃ k : Fin 14, 1 ≤ k.val ∧ 27 * countOdd r k.val ≤ 17 * k.val)) = true := by
  decide +kernel
private def vals1 : List ℕ := [2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma cert1 : (vals1.all fun r => decide (∃ k : Fin 14, 1 ≤ k.val ∧ 27 * countOdd r k.val ≤ 17 * k.val)) = true := by
  decide +kernel
private def vals2 : List ℕ := [5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma cert2 : (vals2.all fun r => decide (∃ k : Fin 14, 1 ≤ k.val ∧ 27 * countOdd r k.val ≤ 17 * k.val)) = true := by
  decide +kernel
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R3_H1_R1_H2_R1.H1 := by
  intro n hn
  have hr : n % 8192 ∈ vals0 ++ vals1 ++ vals2 := by simpa [vals0, vals1, vals2] using hn
  have hall : ((vals0 ++ vals1 ++ vals2).all fun r => decide (∃ k : Fin 14, 1 ≤ k.val ∧ 27 * countOdd r k.val ≤ 17 * k.val)) = true := by
    simp only [List.all_append, cert0, cert1, cert2, Bool.and_self]
  obtain ⟨k, hk, hs⟩ := of_decide_eq_true (List.all_eq_true.mp hall _ hr)
  have hk13 : k.val ≤ 13 := by have := k.isLt; omega
  refine ⟨k.val, hk, hk13, ?_⟩
  change 27 * countOdd n k.val ≤ 17 * k.val
  suffices he : countOdd n k.val = countOdd (n % 8192) k.val by rw [he]; exact hs
  unfold countOdd
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  have hi13 : i + 1 ≤ 13 := by have := mem_range.mp hi; omega
  have hd : 2 ^ (i + 1) ∣ (8192 : ℕ) := by
    refine ⟨2 ^ (12 - i), ?_⟩
    change 2 ^ 13 = 2 ^ (i + 1) * 2 ^ (12 - i)
    rw [← pow_add, show i + 1 + (12 - i) = 13 by omega]
  rw [parity_congr i n (n % 8192) ((Nat.mod_modEq n 8192).symm.of_dvd hd)]
