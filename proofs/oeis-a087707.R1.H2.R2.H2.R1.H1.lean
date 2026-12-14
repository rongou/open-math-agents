import OMAReductions.R_oeis_a087707_R1_H2_R2_H2_R1

-- Step oeis-a087707.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R2.H2.R1
-- Credit: @MatEE404
-- Proof: f^[m] commutes with translation by multiples of 3^m (it turns 3^m q into 5^m q). For each of
-- the 152 residues r modulo 19683 the kernel finds m at most 9 with f^[m] r an integer above r;
-- writing n = r + 3^m (3^(9-m) q) transfers this to n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a087707.R1.H1.R2.H1.lean (via LTS Wiki)

namespace OMA.Proof_oeis_a087707_R1_H2_R2_H2_R1_H1
open OMA.S_oeis_a087707

theorem iterate_translate_pow (j : ℕ) (x : ℚ) (q : ℕ) :
    f^[j] (x + ((3^j*q : ℕ) : ℚ)) = f^[j] x + ((5^j*q : ℕ) : ℚ) := by
  induction j generalizing x q with
  | zero => simp
  | succ j ih =>
    have step : f (x + ((3^(j+1)*q : ℕ) : ℚ)) = f x + ((3^j*(5*q) : ℕ) : ℚ) := by
      unfold f
      rw [Int.ceil_add_natCast]
      push_cast
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
    push_cast
    ring

def classes : List ℕ := [218, 242, 299, 947, 956, 962, 971, 1043, 1082, 1118, 1676, 1685, 1700, 1757, 1811, 2405, 2414, 2420, 2540, 2576, 3149, 3158, 3215, 3230, 3305, 3863, 3872, 3878, 3944, 3998, 4034, 4607, 4673, 4688, 5321, 5330, 5336, 5345, 5402, 5417, 5456, 5492, 6050, 6059, 6065, 6131, 6146, 6185, 6779, 6788, 6803, 6860, 6875, 6914, 6950, 7517, 7523, 7532, 7604, 7643, 7679, 8237, 8246, 8261, 8318, 8333, 8372, 8408, 8975, 8990, 9101, 9137, 9695, 9710, 9719, 9791, 9866, 10424, 10433, 10448, 10505, 10559, 10595, 11153, 11168, 11249, 11882, 11897, 11906, 11963, 11978, 12053, 12611, 12620, 12626, 12692, 12707, 12746, 13340, 13355, 13364, 13421, 14078, 14084, 14093, 14150, 14165, 14204, 14240, 14798, 14807, 14813, 14822, 14879, 14933, 15536, 15608, 15623, 15662, 15698, 16265, 16271, 16280, 16352, 16391, 16427, 16985, 16994, 17066, 17081, 17120, 17156, 17723, 17729, 17738, 17810, 17849, 17885, 18443, 18458, 18467, 18524, 18539, 18614, 19172, 19181, 19187, 19196, 19253, 19268, 19307, 19343]

def good (r m : ℕ) : Bool := decide ((f^[m] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[m] (r : ℚ))

theorem table : classes.all (fun r => (List.range 10).any (fun m => good r m)) = true := by
  decide +kernel

theorem settle (n : ℕ) (hm : n % 19683 ∈ classes) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  have hr := (List.all_eq_true.mp table) (n % 19683) hm
  obtain ⟨m, hmr, hg⟩ := List.any_eq_true.mp hr
  have hm9 : m ≤ 9 := by
    have := List.mem_range.mp hmr
    omega
  have hgood := of_decide_eq_true hg
  set r := n % 19683 with hrdef
  set q := n / 19683 with hqdef
  set K := 3 ^ (9 - m) * q with hK
  have h19683 : 3 ^ m * K = 19683 * q := by
    rw [hK, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm9]
    norm_num
  have decomp : n = r + 3 ^ m * K := by
    rw [h19683, hrdef, hqdef]
    exact (Nat.mod_add_div n 19683).symm
  have shifted : f^[m] (n : ℚ) = f^[m] (r : ℚ) + ((5 ^ m * K : ℕ) : ℚ) := by
    calc
      _ = f^[m] ((r : ℚ) + ((3 ^ m * K : ℕ) : ℚ)) := congrArg (f^[m]) (by exact_mod_cast decomp)
      _ = _ := iterate_translate_pow m r K
  refine ⟨m, ?_, ?_⟩
  · rw [shifted, Rat.add_natCast_den]
    exact hgood.1
  · have hle : 3 ^ m * K ≤ 5 ^ m * K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (by norm_num) m)
    have hleQ : ((3 ^ m * K : ℕ) : ℚ) ≤ ((5 ^ m * K : ℕ) : ℚ) := by exact_mod_cast hle
    have hn : (n : ℚ) = (r : ℚ) + ((3 ^ m * K : ℕ) : ℚ) := by exact_mod_cast decomp
    rw [shifted, hn]
    linarith [hgood.2]

end OMA.Proof_oeis_a087707_R1_H2_R2_H2_R1_H1

set_option maxRecDepth 100000 in
open OMA.Proof_oeis_a087707_R1_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H2_R1.H1 := by
  intro n _ _ member
  apply settle n
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false]
  exact member
