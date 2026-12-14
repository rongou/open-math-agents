import OMAReductions.R_oeis_a087707_R1_H2_R2_H1_R1

-- Step oeis-a087707.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R2.H1.R1
-- Credit: @MatEE404
-- Proof: f^[m] commutes with translation by multiples of 3^m (it turns 3^m q into 5^m q). For each of
-- the 152 residues r modulo 19683 the kernel finds m at most 9 with f^[m] r an integer above r;
-- writing n = r + 3^m (3^(9-m) q) transfers this to n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a087707.R1.H1.R2.H1.lean (via LTS Wiki)

namespace OMA.Proof_oeis_a087707_R1_H2_R2_H1_R1_H1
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

def classes : List ℕ := [17, 29, 110, 179, 746, 758, 767, 836, 908, 917, 929, 1475, 1487, 1496, 1568, 1637, 2204, 2216, 2225, 2294, 2366, 2387, 3023, 3026, 3095, 3104, 3116, 3662, 3674, 3683, 3752, 3755, 3824, 3845, 4481, 4484, 4562, 5132, 5141, 5210, 5213, 5282, 5291, 5303, 5849, 5861, 5870, 5939, 5942, 6020, 6590, 6599, 6671, 6749, 6761, 7307, 7328, 7397, 7469, 7478, 7490, 8036, 8048, 8057, 8129, 8207, 8219, 8765, 8786, 8927, 8948, 9494, 9506, 9584, 9656, 9665, 9677, 10223, 10235, 10244, 10316, 10385, 10406, 10952, 10964, 11042, 11114, 11123, 11693, 11771, 11774, 11843, 11852, 11864, 12410, 12422, 12431, 12500, 12503, 12572, 12581, 13151, 13229, 13232, 13868, 13889, 13958, 13961, 14030, 14039, 14051, 14597, 14609, 14618, 14687, 14690, 15326, 15347, 15419, 15488, 15497, 15509, 16076, 16145, 16217, 16226, 16238, 16784, 16796, 16805, 16877, 16946, 16955, 16967, 17534, 17603, 17684, 17696, 18242, 18254, 18332, 18335, 18404, 18413, 18425, 18971, 18983, 18992, 19061, 19064, 19142, 19154]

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

end OMA.Proof_oeis_a087707_R1_H2_R2_H1_R1_H1

set_option maxRecDepth 100000 in
open OMA.Proof_oeis_a087707_R1_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H1_R1.H1 := by
  intro n _ _ member
  apply settle n
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false]
  exact member
