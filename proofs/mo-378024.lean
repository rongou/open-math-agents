import OMAStatements.S_mo_378024
import Mathlib
-- Credit: @pankajarm

namespace OMA.X173w6C

open OMA.S_mo_378024 Finset

theorem natProd_eq (n : ℕ) (f : ℕ → ℕ) : natProd n f = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natProd, ih, prod_range_succ]

theorem natFact_eq (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natFact, ih, Nat.factorial_succ]

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]

def rowQ (a s : ℕ) : ℚ := ∏ j ∈ range s, ((a + j + 1 : ℕ) : ℚ)

theorem rowQ_pos (a s : ℕ) : 0 < rowQ a s := prod_pos (fun j _ => by positivity)

theorem rowQ_fact (a s : ℕ) : (a.factorial : ℚ) * rowQ a s = ((a + s).factorial : ℚ) := by
  induction s with
  | zero => simp [rowQ]
  | succ s ih =>
    rw [rowQ, prod_range_succ, ← rowQ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ (a + s)]
    push_cast; ring

theorem rowQ_succ (a s : ℕ) : rowQ (a + 1) s * ((a : ℚ) + 1) = rowQ a s * ((a : ℚ) + s + 1) := by
  induction s with
  | zero => simp [rowQ]
  | succ s ih =>
    simp only [rowQ, prod_range_succ] at ih ⊢
    push_cast at ih ⊢
    linear_combination ((a : ℚ) + s + 2) * ih

theorem H0_eq (r s d : ℕ) :
    grassmannH0 r s d = ∏ i ∈ range r, (rowQ (d + i) s / rowQ i s) := by
  unfold grassmannH0 weylNum hookProd
  simp only [natProd_eq]
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  simp [rowQ]

theorem hook_eq (r s : ℕ) : (hookProd r s : ℚ) = ∏ i ∈ range r, rowQ i s := by
  unfold hookProd
  simp only [natProd_eq]
  push_cast
  refine prod_congr rfl (fun i _ => ?_)
  simp [rowQ]

theorem hook_pos (r s : ℕ) : 0 < hookProd r s := by
  unfold hookProd
  simp only [natProd_eq]
  exact prod_pos (fun i _ => prod_pos (fun j _ => by omega))

def P (r s : ℕ) (u : ℚ) : ℚ := ∏ i ∈ range r, ((u + i + s) / (u + i))

theorem P_nonneg (r s : ℕ) (u : ℚ) (hu : 0 ≤ u) : 0 ≤ P r s u :=
  prod_nonneg (fun i _ => by positivity)

theorem H0_succ (r s d : ℕ) :
    grassmannH0 r s (d + 1) = grassmannH0 r s d * P r s ((d : ℚ) + 1) := by
  rw [H0_eq, H0_eq, P, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  have h1 := rowQ_pos (d + i) s
  have h2 := rowQ_pos i s
  have h3 : rowQ (d + i + 1) s = rowQ (d + i) s * ((d : ℚ) + i + s + 1) / ((d : ℚ) + i + 1) := by
    rw [eq_div_iff (by positivity)]
    have := rowQ_succ (d + i) s
    push_cast at this
    linear_combination this
  rw [show d + 1 + i = d + i + 1 by ring, h3]
  field_simp
  ring

theorem H0_zero (r s : ℕ) : grassmannH0 r s 0 = 1 := by
  rw [H0_eq]
  refine prod_eq_one (fun i _ => ?_)
  rw [zero_add]
  exact div_self (rowQ_pos i s).ne'

theorem P_one (r s : ℕ) : P r s 1 = ((r + s).choose r : ℚ) := by
  induction r with
  | zero => simp [P]
  | succ r ih =>
    rw [P, prod_range_succ, ← P, ih]
    have h := Nat.add_one_mul_choose_eq (r + s) r
    have h' : ((r + s : ℚ) + 1) * ((r + s).choose r : ℚ) =
        ((r + s + 1).choose (r + 1) : ℚ) * ((r : ℚ) + 1) := by exact_mod_cast h
    rw [show r + 1 + s = r + s + 1 by ring]
    field_simp
    linear_combination h'

theorem P_ge (r s : ℕ) (hs : 1 ≤ s) : (r : ℚ) + 1 ≤ P r s 1 := by
  induction r with
  | zero => simp [P]
  | succ r ih =>
    rw [P, prod_range_succ, ← P]
    have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
    have hpos : (0 : ℚ) < 1 + r := by positivity
    rw [mul_div_assoc', le_div_iff₀ hpos]
    push_cast
    nlinarith

theorem KI (r s : ℕ) (hs : 1 ≤ s) (u : ℚ) (hu : 1 ≤ u) :
    P r s u ≤ 1 + (P r s 1 - 1) / u := by
  induction r with
  | zero => simp [P]
  | succ r ih =>
    have hN := P_ge r s hs
    have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
    have hu0 : (0 : ℚ) < u := by linarith
    have hr0 : (0 : ℚ) ≤ r := by positivity
    have e1 : P (r + 1) s u = P r s u * ((u + r + s) / (u + r)) := by
      simp only [P, prod_range_succ]
    have e2 : P (r + 1) s 1 = P r s 1 * ((1 + r + s) / (1 + r)) := by
      simp only [P, prod_range_succ]
    rw [e1, e2]
    set N := P r s 1
    have hA : 0 ≤ (u + r + s) / (u + r) := by positivity
    calc P r s u * ((u + r + s) / (u + r))
        ≤ (1 + (N - 1) / u) * ((u + r + s) / (u + r)) := mul_le_mul_of_nonneg_right ih hA
      _ ≤ 1 + (N * ((1 + r + s) / (1 + r)) - 1) / u := by
        have key : (1 + (N * ((1 + r + s) / (1 + r)) - 1) / u) -
            (1 + (N - 1) / u) * ((u + r + s) / (u + r)) =
            s * (u - 1) * (N - r - 1) / (u * (u + r) * (1 + r)) := by
          field_simp
          ring
        have : 0 ≤ s * (u - 1) * (N - r - 1) / (u * (u + r) * (1 + r)) := by
          apply div_nonneg
          · apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          · positivity
        linarith

theorem part2a (r s d : ℕ) (hs : 1 ≤ s) :
    grassmannH0 r s d ≤ (((r + s).choose r + d - 1).choose d : ℚ) := by
  obtain ⟨M, hM⟩ : ∃ M, (r + s).choose r = M + 1 :=
    ⟨(r + s).choose r - 1, (Nat.succ_pred_eq_of_pos (Nat.choose_pos (by omega))).symm⟩
  rw [hM]
  have hP1 : P r s 1 = (M : ℚ) + 1 := by rw [P_one, hM]; push_cast; ring
  induction d with
  | zero => simp [H0_zero]
  | succ d ih =>
    rw [H0_succ]
    have hT := KI r s hs ((d : ℚ) + 1) (by
      have : (0 : ℚ) ≤ d := by positivity
      linarith)
    rw [hP1] at hT
    have hTn := P_nonneg r s ((d : ℚ) + 1) (by positivity)
    have hC : (0 : ℚ) ≤ ((M + 1 + d - 1).choose d : ℚ) := by positivity
    have h := Nat.add_one_mul_choose_eq (M + d) d
    have h' : ((M : ℚ) + d + 1) * ((M + d).choose d : ℚ) =
        ((M + d + 1).choose (d + 1) : ℚ) * ((d : ℚ) + 1) := by exact_mod_cast h
    rw [show M + 1 + d - 1 = M + d by omega] at ih hC
    rw [show M + 1 + (d + 1) - 1 = M + d + 1 by omega]
    calc grassmannH0 r s d * P r s ((d : ℚ) + 1)
        ≤ ((M + d).choose d : ℚ) * P r s ((d : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right ih hTn
      _ ≤ ((M + d).choose d : ℚ) * (1 + ((M : ℚ) + 1 - 1) / ((d : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left hT hC
      _ = ((M + d + 1).choose (d + 1) : ℚ) := by
        have hd : (0 : ℚ) < (d : ℚ) + 1 := by positivity
        field_simp
        linear_combination h'

theorem H0_symm (r s d : ℕ) : grassmannH0 r s d = grassmannH0 s r d := by
  unfold grassmannH0 weylNum hookProd
  simp only [natProd_eq]
  rw [prod_comm (s := range r), prod_comm (s := range r) (t := range s) (f := fun i j => i + j + 1)]
  congr 2
  · refine prod_congr rfl (fun _ _ => prod_congr rfl (fun _ _ => by ring))
  · refine prod_congr rfl (fun _ _ => prod_congr rfl (fun _ _ => by ring))

theorem hook_symm (r s : ℕ) : hookProd r s = hookProd s r := by
  unfold hookProd
  simp only [natProd_eq]
  rw [prod_comm]
  refine prod_congr rfl (fun _ _ => prod_congr rfl (fun _ _ => by ring))

theorem H0_one_left (s d : ℕ) : grassmannH0 1 s d = ((s + d).choose d : ℚ) := by
  rw [H0_eq]
  simp only [range_one, prod_singleton, add_zero]
  have h1 := rowQ_fact d s
  have h2 := rowQ_fact 0 s
  rw [Nat.factorial_zero, zero_add, Nat.cast_one, one_mul] at h2
  rw [add_comm s d, Nat.cast_add_choose, ← h1, h2]
  have := (Nat.factorial_pos d)
  have : (0 : ℚ) < (d.factorial : ℚ) := by exact_mod_cast this
  field_simp


theorem deg_eq (r s : ℕ) :
    grassmannDeg r s = ((r * s).factorial : ℚ) / ∏ i ∈ range r, rowQ i s := by
  rw [grassmannDeg, natFact_eq, hook_eq]

theorem deg_le (r s : ℕ) : grassmannDeg r s ≤ ((r * s).factorial : ℚ) := by
  rw [grassmannDeg, natFact_eq]
  have h : (1 : ℚ) ≤ (hookProd r s : ℚ) := by exact_mod_cast hook_pos r s
  exact div_le_self (by positivity) h

theorem fact_le_pow (r s : ℕ) : ((r * s).factorial : ℚ) ≤ ((r : ℚ) * s) ^ (r * s) := by
  have := Nat.factorial_le_pow (r * s)
  exact_mod_cast this

theorem cB_ge (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.centralBinom_eq_two_mul_choose] at ih ⊢
    have h := Nat.succ_mul_centralBinom_succ m
    rw [pow_succ]
    have : (m + 1) * (2 ^ m * 2) ≤ (m + 1) * Nat.centralBinom (m + 1) := by
      rw [h]; nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)

theorem cat_eq (m : ℕ) (hm : 1 ≤ m) :
    cataneseLambda (2 * m - 1) (m - 1) 1 = (2 * m).choose m - 1 := by
  unfold cataneseLambda
  rw [binom_eq, binom_eq, Nat.choose_one_right]
  rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega]

theorem sq_le_three_pow (m : ℕ) (hm : 10 ≤ m) : m * m ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

theorem cube_lt_two_pow (m : ℕ) (hm : 10 ≤ m) : m * m * m + 1 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

theorem part5c (m : ℕ) (hm : 10 ≤ m) :
    grassmannDeg m m < ((3 : ℚ) ^ cataneseLambda (2 * m - 1) (m - 1) 1) := by
  rw [cat_eq m (by omega)]
  have h1 := deg_le m m
  have h2 : (m * m).factorial ≤ (m * m) ^ (m * m) := Nat.factorial_le_pow _
  have h3 : (m * m) ^ (m * m) ≤ (3 ^ m) ^ (m * m) :=
    Nat.pow_le_pow_left (sq_le_three_pow m hm) _
  have h4 : (3 ^ m) ^ (m * m) < 3 ^ (2 ^ m - 1) := by
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    have := cube_lt_two_pow m hm
    have e : m * (m * m) = m * m * m := by ring
    omega
  have h5 : 3 ^ (2 ^ m - 1) ≤ 3 ^ ((2 * m).choose m - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have := cB_ge m
    omega
  have h6 : (m * m).factorial < 3 ^ ((2 * m).choose m - 1) := by omega
  have h7 : ((m * m).factorial : ℚ) < ((3 : ℚ) ^ ((2 * m).choose m - 1)) := by exact_mod_cast h6
  linarith

theorem deg_one_left (s : ℕ) : grassmannDeg 1 s = 1 := by
  rw [deg_eq]
  simp only [range_one, prod_singleton, one_mul]
  have h2 := rowQ_fact 0 s
  rw [Nat.factorial_zero, zero_add, Nat.cast_one, one_mul] at h2
  rw [h2]
  have : (0 : ℚ) < (s.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos s
  field_simp

theorem deg_two (s : ℕ) : grassmannDeg 2 s * ((s : ℚ) + 1) = ((2 * s).choose s : ℚ) := by
  rw [deg_eq]
  simp only [show range 2 = {0, 1} by rfl, prod_insert (by simp : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    prod_singleton]
  have h1 := rowQ_fact 1 s
  have h2 := rowQ_fact 0 s
  rw [Nat.factorial_zero, zero_add, Nat.cast_one, one_mul] at h2
  rw [Nat.factorial_one, Nat.cast_one, one_mul, add_comm 1 s, Nat.factorial_succ] at h1
  rw [h1, h2, two_mul, Nat.cast_add_choose]
  have : (0 : ℚ) < (s.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos s
  push_cast
  field_simp

theorem deg_symm (r s : ℕ) : grassmannDeg r s = grassmannDeg s r := by
  rw [grassmannDeg, grassmannDeg, hook_symm, mul_comm]

end OMA.X173w6C

open OMA.S_mo_378024 OMA.X173w6C in
theorem OMA.solution : type_of% @OMA.S_mo_378024.main := by
  refine ⟨⟨fun r s d => H0_symm r s d, fun r s => H0_zero r s, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨deg_symm, deg_one_left, ?_, fun s => by rw [binom_eq]; exact deg_two s, ?_⟩,
    ⟨?_, fun r s => by rw [natFact_eq]; exact deg_le r s,
      fun r s => by rw [natFact_eq]; exact fact_le_pow r s⟩,
    ⟨fun m _ => by rw [binom_eq]; exact cB_ge m, ?_, part5c⟩⟩
  · intro r s
    rw [show (1 : ℕ) = 0 + 1 from rfl, H0_succ, H0_zero, one_mul, binom_eq]
    have := P_one r s
    simpa using this
  · intro s d
    rw [H0_one_left, binom_eq]
  · intro r d
    rw [H0_symm, H0_one_left, binom_eq]
  · norm_num [grassmannH0, weylNum, hookProd, natProd]
  · intro r s d _ hs
    rw [binom_eq, binom_eq]
    exact part2a r s d hs
  · intro n k d hkn
    have h := part2a (k + 1) (n - k) d (by omega)
    rw [show k + 1 + (n - k) = n + 1 by omega] at h
    unfold pluckerLambda
    rw [binom_eq, binom_eq, Nat.choose_symm_of_eq_add (show n + 1 = (n - k) + (k + 1) by omega)]
    have hle : (n + 1).choose (k + 1) + d - 1 ≤ (n + 1).choose (k + 1) + d := by omega
    have h2 : ((((n + 1).choose (k + 1) + d - 1).choose d : ℕ) : ℚ) ≤
        (((n + 1).choose (k + 1) + d).choose d : ℕ) := by
      exact_mod_cast Nat.choose_le_choose d hle
    have hpos : 1 ≤ ((n + 1).choose (k + 1) + d).choose d := Nat.choose_pos (by omega)
    have h3 : ((((n + 1).choose (k + 1) + d).choose d - 1 : ℕ) : ℚ) + 1 =
        (((n + 1).choose (k + 1) + d).choose d : ℕ) := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    rw [h3]
    linarith
  · intro n k hkn
    unfold cataneseLambda sharpPluckerLambda
    simp only [binom_eq, Nat.choose_one_right, Nat.add_sub_cancel]
    refine ⟨trivial, ?_⟩
    rw [Nat.choose_symm_of_eq_add (show n + 1 = (n - k) + (k + 1) by omega)]
  · intro r
    rw [deg_symm, deg_one_left]
  · norm_num [grassmannDeg, hookProd, natProd, natFact]
  · intro s
    have h := deg_two s
    have hc : ((2 * s).choose s : ℚ) ≤ (4 : ℚ) ^ s := by
      have := Nat.centralBinom_le_four_pow s
      rw [Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    have hd : 0 ≤ grassmannDeg 2 s := by
      rw [grassmannDeg]; positivity
    have hs : (0 : ℚ) ≤ s := by positivity
    nlinarith
  · intro m hm
    rw [cat_eq m hm]
    apply Nat.pow_le_pow_right (by norm_num)
    have := cB_ge m
    omega
