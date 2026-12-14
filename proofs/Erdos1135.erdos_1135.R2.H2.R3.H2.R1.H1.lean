import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1

-- Step Erdos1135.erdos_1135.R2.H2.R3.H2.R1.H1
-- Credit: @shingokmg
-- Method: for each s in [95, 134] a table gives k0 = the least k with 2^k > 3^s (certified by
-- 2^(k0-1) ≤ 3^s), so 3^s < 2^k forces k0 ≤ k; and 6145^s < 2^k0 * 2048^s is checked by the kernel.

namespace OMA.P_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H1

def K : List ℕ := [151, 153, 154, 156, 157, 159, 161, 162, 164, 165, 167, 169, 170, 172, 173, 175, 176, 178, 180, 181, 183, 184, 186, 188, 189, 191, 192, 194, 195, 197, 199, 200, 202, 203, 205, 207, 208, 210, 211, 213]

lemma table : (List.range 40).all (fun i =>
    decide (2 ^ (K.getD i 0 - 1) ≤ 3 ^ (i + 95)) &&
      decide (6145 ^ (i + 95) < 2 ^ (K.getD i 0) * 2048 ^ (i + 95))) = true := by
  decide +kernel

lemma kpos : (List.range 40).all (fun i => decide (1 ≤ K.getD i 0)) = true := by decide +kernel

end OMA.P_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H1

open OMA.P_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1.H1 := by
  intro s k h1 h2 h3 h4
  have hi := List.all_eq_true.mp table (s - 95) (List.mem_range.mpr (by omega))
  have hp := List.all_eq_true.mp kpos (s - 95) (List.mem_range.mpr (by omega))
  rw [show s - 95 + 95 = s by omega] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi hp
  set k0 := K.getD (s - 95) 0
  have hlt : 2 ^ (k0 - 1) < 2 ^ k := lt_of_le_of_lt hi.1 h3
  have hk : k0 - 1 < k := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
  have hle : 2 ^ k0 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.mul_le_mul_right (2048 ^ s) hle
  omega
