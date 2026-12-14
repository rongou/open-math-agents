import OMAStatements.S_mo_472018
import Mathlib

/-!
Write `S p = x p` and `T p = x (p (x + 1) - p (x))`, so `R (2 n + 1) = S (R n)` and
`R (2 n) = T (R n)` for every `n`. Both sides of the second conjecture are `T^(m-1)` applied to
`T S (R k)` and to `(T + S + S T) (R k)`, and `T S = T + S + S T` is a direct polynomial identity.
The second conjecture gives the recurrence of `a` for `n ↦ R n (1)`, so `a n = R n (1)` by strong
induction. For `q < 2^m` the last `m` binary digits of `2^m n + q` give an additive map `L` with
`R (2^m n + q) = L (R n)`, and `R (2^j - 1) = x^(j+1)`; then
`b (n, m, q) = ∑_i [x^i] R n · L (x^i) (1) = L (R n) (1) = a (2^m n + q)`.
-/

open OMA.S_mo_472018 Polynomial

/-- `S p = x p`. -/
noncomputable def S : ℤ[X] →+ ℤ[X] := AddMonoidHom.mulLeft X

/-- `T p = x (p (x + 1) - p (x))`. -/
noncomputable def T : ℤ[X] →+ ℤ[X] where
  toFun p := X * (p.comp (X + 1) - p)
  map_zero' := by simp
  map_add' p q := by simp only [add_comp]; ring

lemma S_apply (p : ℤ[X]) : S p = X * p := rfl
lemma T_apply (p : ℤ[X]) : T p = X * (p.comp (X + 1) - p) := rfl

/-- The operator identity `T S = T + S + S T`. -/
lemma TS (p : ℤ[X]) : T (S p) = T p + S p + S (T p) := by
  simp only [S_apply, T_apply, mul_comp, X_comp, sub_comp]
  ring

lemma R_zero : R 0 = X := by rw [R]

lemma R_odd (n : ℕ) : R (2 * n + 1) = S (R n) := by
  rw [R, S_apply]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [h1, h2]

lemma R_even (n : ℕ) : R (2 * n) = T (R n) := by
  rcases n with _ | n
  · simp [R_zero, T_apply]
  · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, R, T_apply]
    have h1 : ¬ (2 * n + 1 + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    simp only [h1, h2, if_false]

lemma R_pow_mul (m n : ℕ) : R (2 ^ m * n) = (⇑T)^[m] (R n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc, R_even, ih, Function.iterate_succ_apply']

lemma iterate_add (f : ℤ[X] →+ ℤ[X]) (m : ℕ) (p q : ℤ[X]) :
    (⇑f)^[m] (p + q) = (⇑f)^[m] p + (⇑f)^[m] q := by
  induction m generalizing p q with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply, map_add, ih]

lemma second (m k : ℕ) (hm : 0 < m) :
    R (2 ^ m * (2 * k + 1)) = R (2 ^ m * k) + R (2 ^ (m - 1) * (2 * k + 1)) +
      R (2 ^ (m - 1) * (4 * k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [R_pow_mul, R_pow_mul, R_pow_mul, R_pow_mul, R_odd,
    show 4 * k + 1 = 2 * (2 * k) + 1 by ring, R_odd, R_even,
    Function.iterate_succ_apply, Function.iterate_succ_apply, TS, iterate_add, iterate_add]

lemma R_eval_spec : IsA329369 (fun n => (R n).eval 1) := by
  refine ⟨by simp [R_zero], ?_, ?_⟩
  · intro k
    simp [R_odd, S_apply]
  · intro m k hm
    simp only [second m k hm, eval_add]

lemma unique (a : ℕ → ℤ) (ha : IsA329369 a) : ∀ n, a n = (R n).eval 1 := by
  obtain ⟨h0, hodd, heven⟩ := ha
  obtain ⟨_, hodd', heven'⟩ := R_eval_spec
  dsimp only at hodd' heven'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [h0, R_zero]
      · obtain ⟨m, j, hj, hkj⟩ := Nat.exists_eq_two_pow_mul_odd (n := 2 * k) (by omega)
        obtain ⟨l, rfl⟩ := hj
        have hm : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · simp at hkj; omega
          · exact h
        rw [hkj, heven m l hm, heven' m l hm]
        have hp : 2 ^ (m - 1) ≥ 1 := Nat.one_le_two_pow
        have hpm : 2 ^ m = 2 * 2 ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hlt1 : 2 ^ m * l < 2 ^ m * (2 * l + 1) := by
          apply Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        have hlt2 : 2 ^ (m - 1) * (2 * l + 1) < 2 ^ m * (2 * l + 1) := by
          rw [hpm]; nlinarith
        have hlt3 : 2 ^ (m - 1) * (4 * l + 1) < 2 ^ m * (2 * l + 1) := by
          rw [hpm]; nlinarith
        rw [← hkj] at hlt1 hlt2 hlt3
        rw [ih _ hlt1, ih _ hlt2, ih _ hlt3]
    · rw [hodd, hodd', ih k (by omega)]

lemma low_bits : ∀ m q, q < 2 ^ m → ∃ L : ℤ[X] →+ ℤ[X], ∀ n, R (2 ^ m * n + q) = L (R n) := by
  intro m
  induction m with
  | zero =>
    intro q hq
    refine ⟨AddMonoidHom.id _, fun n => ?_⟩
    have : q = 0 := by simpa using hq
    simp [this]
  | succ m ih =>
    intro q hq
    obtain ⟨L, hL⟩ := ih (q / 2) (by rw [pow_succ] at hq; omega)
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · refine ⟨T.comp L, fun n => ?_⟩
      have : 2 ^ (m + 1) * n + q = 2 * (2 ^ m * n + q / 2) := by
        rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]; omega
      rw [this, R_even, hL]; rfl
    · refine ⟨S.comp L, fun n => ?_⟩
      have : 2 ^ (m + 1) * n + q = 2 * (2 ^ m * n + q / 2) + 1 := by
        rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]; omega
      rw [this, R_odd, hL]; rfl

lemma R_mersenne (j : ℕ) : R (2 ^ j - 1) = X ^ (j + 1) := by
  induction j with
  | zero => simp [R_zero]
  | succ j ih =>
    have : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
      have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
    rw [this, R_odd, ih, S_apply]; ring

lemma coeff_zero_R (n : ℕ) : (R n).coeff 0 = 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [R_even, T_apply]; simp
  · rw [R_odd, S_apply]; simp

lemma first (a : ℕ → ℤ) (ha : IsA329369 a) (n m q : ℕ) (hq : q < 2 ^ m) :
    b a n m q = a (2 ^ m * n + q) := by
  obtain ⟨L, hL⟩ := low_bits m q hq
  have hu := unique a ha
  have key : ∀ i, 1 ≤ i → a (2 ^ m * (2 ^ (i - 1) - 1) + q) = (L (X ^ i)).eval 1 := by
    intro i hi
    rw [hu, hL, R_mersenne, show i - 1 + 1 = i by omega]
  unfold b
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [key i (Finset.mem_Icc.mp hi).1])]
  rw [hu, hL]
  conv_rhs => rw [(R n).as_sum_range' ((R n).natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, eval_finsetSum, Finset.range_eq_Ico]
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [coeff_zero_R, map_zero, C_0, zero_mul, eval_zero, zero_add]
  apply Finset.sum_congr (by ext i; simp <;> omega)
  intro i _
  rw [← smul_X_eq_monomial, map_zsmul, eval_smul, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_472018.main :=
  ⟨⟨_, R_eval_spec⟩, first, second⟩
