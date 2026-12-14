import OMAReductions.R_oeis_a006960_R1_H2_R1

-- Step oeis-a006960.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a006960.R1.H2.R1
-- H1 := ∀ k : ℕ, 80 ≤ k → k ≤ 120 → k % 2 = 1 → ¬ IsPalindrome (revAdd^[k] 196)
-- Certificate: a structural digit function equal to Nat.digits; the odd iterates 81..119 of 196 are checked one by one.

section P2RA196

def p2_dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: p2_dg f (n / 10)

theorem p2_dg_eq : ∀ f n : ℕ, n ≤ f → p2_dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [p2_dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [p2_dg]
    · rw [p2_dg, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        ih (n / 10) (by omega)]

def p2_step (n : ℕ) : ℕ := n + Nat.ofDigits 10 (p2_dg n n).reverse

def p2_it : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => p2_it k (p2_step n)

theorem p2_step_eq (n : ℕ) : OMA.S_oeis_a006960.revAdd n = p2_step n := by
  simp only [OMA.S_oeis_a006960.revAdd, OMA.S_oeis_a006960.reverse, p2_step,
    p2_dg_eq n n le_rfl]

theorem p2_it_eq : ∀ k n : ℕ, OMA.S_oeis_a006960.revAdd^[k] n = p2_it k n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply, p2_step_eq, ih]
    rfl

def p2_pal (m : ℕ) : Bool := p2_dg m m == (p2_dg m m).reverse

theorem p2_pal_false (m : ℕ) (h : p2_pal m = false) : ¬ OMA.S_oeis_a006960.IsPalindrome m := by
  intro hp
  unfold OMA.S_oeis_a006960.IsPalindrome at hp
  simp only [p2_pal, p2_dg_eq m m le_rfl, hp, beq_self_eq_true] at h
  exact Bool.noConfusion h

/-- `p2_go lo f k n`: for the `f` iterates starting from `n`, which carries index `k`,
every odd index at least `lo` is not a palindrome. -/
def p2_go (lo : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, n => (decide (k < lo) || k % 2 == 0 || !p2_pal n) && p2_go lo f (k + 1) (p2_step n)

theorem p2_go_sound (lo : ℕ) : ∀ f k n : ℕ, p2_go lo f k n = true →
    ∀ j, j < f → lo ≤ k + j → (k + j) % 2 = 1 → p2_pal (p2_it j n) = false := by
  intro f
  induction f with
  | zero => intro k n _ j hj; omega
  | succ f ih =>
    intro k n h j hj hlo hev
    simp only [p2_go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hA, hB⟩ := h
    cases j with
    | zero =>
      show p2_pal n = false
      rcases hA with (hA | hA) | hA
      · omega
      · omega
      · exact hA
    | succ j =>
      show p2_pal (p2_it j (p2_step n)) = false
      exact ih (k + 1) (p2_step n) hB j (by omega) (by omega) (by omega)

end P2RA196

theorem p2_cert : p2_go 80 121 0 196 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1.H1 := by
  intro k h1 h2 h3
  rw [p2_it_eq]
  apply p2_pal_false
  exact p2_go_sound 80 121 0 196 p2_cert k (by omega) (by omega) (by omega)
