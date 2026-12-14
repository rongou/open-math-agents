import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1

-- Step oeis-a087707.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R1.H2.R1.H3.R1
-- Credit: @MatEE404
-- Proof: f^[m] commutes with translation by multiples of 3^m (it turns 3^m q into 5^m q). For each of
-- the 32 residues r modulo 59049 the kernel finds m at most 10 with f^[m] r an integer above r;
-- writing n = r + 3^m (3^(10-m) q) transfers this to n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a087707.R1.H1.R2.H1.lean (via LTS Wiki)

namespace OMA.Proof_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H1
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

def classes : List ℕ := [2690, 4049, 4148, 5507, 9251, 10709, 13625, 15083, 20186, 21644, 24488, 25946, 28853, 30311, 31049, 32507, 35414, 35423, 36872, 36881, 39788, 41246, 41984, 43442, 45602, 46349, 47060, 47807, 52163, 53621, 56537, 57995]

def good (r m : ℕ) : Bool := decide ((f^[m] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[m] (r : ℚ))

theorem table : classes.all (fun r => (List.range 11).any (fun m => good r m)) = true := by
  decide +kernel

theorem settle (n : ℕ) (hm : n % 59049 ∈ classes) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  have hr := (List.all_eq_true.mp table) (n % 59049) hm
  obtain ⟨m, hmr, hg⟩ := List.any_eq_true.mp hr
  have hm9 : m ≤ 10 := by
    have := List.mem_range.mp hmr
    omega
  have hgood := of_decide_eq_true hg
  set r := n % 59049 with hrdef
  set q := n / 59049 with hqdef
  set K := 3 ^ (10 - m) * q with hK
  have h59049 : 3 ^ m * K = 59049 * q := by
    rw [hK, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm9]
    norm_num
  have decomp : n = r + 3 ^ m * K := by
    rw [h59049, hrdef, hqdef]
    exact (Nat.mod_add_div n 59049).symm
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

end OMA.Proof_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H1

set_option maxRecDepth 100000 in
open OMA.Proof_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n _ _ _ _ member
  apply settle n
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false]
  exact member
