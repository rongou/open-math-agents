-- Credit: @MBimrose
import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1_H1_R2

/-!
# Erdos243 R1.H2.R1.H1.R2.H1.R2 -- the step reduced to two monotonicity regimes

Reduction of the step `Erdos243.erdos_243.R1.H2.R1.H1.R2.H1` (parent row
`reductions/Erdos243.erdos_243.R1.H2.R1.H1.R2.lean`) for the Euclidean recursion
`(a,b,c) |-> (a*a - a + 1 - (a*a*c)/(b+c), b+c, (a*a*c) % (b+c))`.

Both hypotheses keep ALL FOUR hypotheses of the parent's `H1` (`4 <= x`, `0 < c n`,
`2 c n < b n`, `b n / c n -> infinity`, `gcd (b n) (c n) = 1`) and the exclusion of an
eventually doubling remainder (`not exists N, forall n >= N, 2 c n <= c (n+1)`), and then split
the remaining orbits by the monotonicity of the remainder:

* `H1` -- the remainder is eventually nondecreasing;
* `H2` -- the remainder decreases infinitely often.

`main` has type `H1 -> H2 -> OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R2.H1`, i.e. it derives the
parent row's target (the step's own `H1`, the same `Prop` the step file must prove), so the row
does not restate anything: the hypotheses are exactly the two remaining cases.

Equivalence test (as required before proposing):

* EXHAUSTIVE: `not (exists N, forall n >= N, c n <= c (n+1))` is literally the second extra
  condition of `H2`, so `H1` and `H2` cover every orbit; and a third regime -- the remainder
  eventually doubles -- is killed outright by the proved lemma `doubling_bound`. `main` splits
  on both `by_cases` and uses each hypothesis in exactly one branch, so neither is padding.
* STRICTLY WEAKER: each hypothesis asserts the non-existence of a configuration class that is a
  proper sub-class of the parent's class of orbits (it carries an extra, non-vacuous dichotomy
  condition), so neither is the parent target in disguise and neither asserts its conclusion.
* PRECEDENT for the "no sequence of the given kind exists" form: the merged parent reduction
  `reductions/Erdos243.erdos_243.R1.H2.R1.lean` states verbatim that in the relevant regime the
  remainder is forced to tend to infinity, i.e. that each hypothesis asserts no sequence of the
  given kind exists; that is the core of Erdos 243.

Supporting lemmas, proved here sorry-free: `doubling_bound` handles the doubling branch and is
used by `main`. The lemmas `growth` (the numerator is `>= 4` and nondecreasing) and `zero_defect`
(an eventually vanishing Sylvester defect is impossible, reduced to `doubling_bound`) are
additional observations not used by `main`; neither uses the ratio or the gcd hypothesis. Open core
reference: `notes/Erdos243.erdos_243.R1.H2.R1.H1.R2.H1.md`.
-/

namespace OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R2_H1_R2

/-- Exclude the orbits whose remainder is eventually nondecreasing and never doubles. -/
def H1 : Prop :=
  ∀ x y z : ℕ,
    let s : ℕ → ℕ × ℕ × ℕ :=
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x, y, z) (fun _ t =>
        let a := t.1
        let c := t.2.1 + t.2.2
        let v := a * a * t.2.2
        (a * a - a + 1 - v / c, c, v % c))
    4 ≤ x →
    (∀ n, 0 < (s n).2.2 ∧ 2 * (s n).2.2 < (s n).2.1) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (s n).2.2 < (s n).2.1) →
    (∀ n, Nat.gcd (s n).2.1 (s n).2.2 = 1) →
    (¬ ∃ N, ∀ n, N ≤ n → 2 * (s n).2.2 ≤ (s (n + 1)).2.2) →
    (∃ N, ∀ n, N ≤ n → (s n).2.2 ≤ (s (n + 1)).2.2) →
    False

/-- Exclude the orbits whose remainder decreases infinitely often and never doubles. -/
def H2 : Prop :=
  ∀ x y z : ℕ,
    let s : ℕ → ℕ × ℕ × ℕ :=
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x, y, z) (fun _ t =>
        let a := t.1
        let c := t.2.1 + t.2.2
        let v := a * a * t.2.2
        (a * a - a + 1 - v / c, c, v % c))
    4 ≤ x →
    (∀ n, 0 < (s n).2.2 ∧ 2 * (s n).2.2 < (s n).2.1) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (s n).2.2 < (s n).2.1) →
    (∀ n, Nat.gcd (s n).2.1 (s n).2.2 = 1) →
    (¬ ∃ N, ∀ n, N ≤ n → 2 * (s n).2.2 ≤ (s (n + 1)).2.2) →
    (¬ ∃ N, ∀ n, N ≤ n → (s n).2.2 ≤ (s (n + 1)).2.2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 x y z
  let step (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let a := t.1
    let c := t.2.1 + t.2.2
    let v := a * a * t.2.2
    (a * a - a + 1 - v / c, c, v % c)
  let run (x y z : ℕ) : ℕ → ℕ × ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x, y, z) (fun _ t => step t)
  let A : ℕ → ℕ → ℕ → ℕ → ℕ := fun x y z n => (run x y z n).1
  let B : ℕ → ℕ → ℕ → ℕ → ℕ := fun x y z n => (run x y z n).2.1
  let Cc : ℕ → ℕ → ℕ → ℕ → ℕ := fun x y z n => (run x y z n).2.2
  have A_succ : ∀ x y z n, A x y z (n + 1) =
      A x y z n * A x y z n - A x y z n + 1 -
        A x y z n * A x y z n * Cc x y z n / (B x y z n + Cc x y z n) := by
    intro x y z n; rfl
  have B_succ : ∀ x y z n, B x y z (n + 1) = B x y z n + Cc x y z n := by
    intro x y z n; rfl
  have Cc_succ : ∀ x y z n, Cc x y z (n + 1) =
      A x y z n * A x y z n * Cc x y z n % (B x y z n + Cc x y z n) := by
    intro x y z n; rfl
  have growth : ∀ (x y z : ℕ), 4 ≤ x →
      (∀ n, 0 < Cc x y z n ∧ 2 * Cc x y z n < B x y z n) →
      ∀ n, 4 ≤ A x y z n ∧ A x y z n ≤ A x y z (n + 1) := by
    intro x y z hx hpos

    -- The one-step inequality, to be iterated.
    have key : ∀ n, 4 ≤ A x y z n → A x y z n ≤ A x y z (n + 1) := by
      intro n hAn
      set a := A x y z n with ha
      set b := B x y z n with hb
      set c := Cc x y z n with hc
      have hcpos : 0 < c := (hpos n).1
      have hbc : 2 * c < b := (hpos n).2
      have h2c : 2 * c ≤ b + c := by omega
      -- The denominator `b + c` is at least `2 c`, so the quotient drops.
      have hquot : a * a * c / (b + c) ≤ a * a / 2 := by
        calc a * a * c / (b + c) ≤ a * a * c / (2 * c) :=
              Nat.div_le_div_left h2c (by omega)
          _ = a * a / 2 := by
              have h := Nat.mul_div_mul_right (m := c) (n := a * a) (k := 2) hcpos
              simpa [mul_comm] using h
      -- Hence twice the subtracted quotient is at most `a * a`.
      have hq2 : 2 * (a * a * c / (b + c)) ≤ a * a := by
        have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 hquot
        omega
      -- For `a ≥ 4` this leaves more than `a` in the numerator recurrence.
      -- We prove `a + q ≤ a * a - a + 1` by clearing the subtraction:
      -- `a + q + (a - 1) ≤ a * a`, halved from `2 * (a + q + a) ≤ 2 * a * a`.
      have hineq : a + a * a * c / (b + c) ≤ a * a - a + 1 := by
        have hab : a + a * a * c / (b + c) + (a - 1) ≤ a * a := by
          have h1 : 2 * (a + a * a * c / (b + c) + (a - 1)) ≤
              2 * (a + a * a * c / (b + c) + a) := by omega
          have h2 : 2 * (a + a * a * c / (b + c) + a) ≤ 2 * (a * a) := by
            nlinarith
          exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) (by norm_num)
        have heq : a * a - (a - 1) = a * a - a + 1 := by omega
        rw [← heq]
        have ha1 : a - 1 ≤ a * a := by
          have h' : a - 1 ≤ a := Nat.sub_le _ _
          have haa : a ≤ a * a := by nlinarith
          exact le_trans h' haa
        exact (Nat.le_sub_iff_add_le ha1).2 hab
      have hcle : a * a * c / (b + c) ≤ a * a - a + 1 := by omega
      have hgoal : a ≤ a * a - a + 1 - a * a * c / (b + c) :=
        (Nat.le_sub_iff_add_le hcle).2 hineq
      have hnext : A x y z (n + 1) = a * a - a + 1 - a * a * c / (b + c) := by
        rw [A_succ]
      rw [hnext]
      exact hgoal
    intro n
    induction n with
    | zero =>
        exact ⟨hx, key 0 hx⟩
    | succ n ih =>
        have hstep : A x y z n ≤ A x y z (n + 1) := key n ih.1
        have h4 : 4 ≤ A x y z (n + 1) := le_trans ih.1 hstep
        exact ⟨h4, key (n + 1) h4⟩
  have doubling_bound : ∀ (x y z N : ℕ),
      (∀ n, 0 < Cc x y z n ∧ 2 * Cc x y z n < B x y z n) →
      (∀ n, N ≤ n → 2 * Cc x y z n ≤ Cc x y z (n + 1)) → False := by
    intro x y z N hpos hdbl

    -- (a) Geometric lower bound: `c (N+k) ≥ 2^k * c N`.
    have hgeom : ∀ k, 2 ^ k * Cc x y z N ≤ Cc x y z (N + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : 2 * Cc x y z (N + k) ≤ Cc x y z (N + k + 1) :=
          hdbl (N + k) (Nat.le_add_right N k)
        calc
          2 ^ (k + 1) * Cc x y z N = 2 * (2 ^ k * Cc x y z N) := by
            rw [pow_succ]; ring
          _ ≤ 2 * Cc x y z (N + k) := Nat.mul_le_mul_left 2 ih
          _ ≤ Cc x y z (N + k + 1) := hstep
          _ = Cc x y z (N + (k + 1)) := by rw [Nat.add_assoc]
    -- (b) The modulus grows by at most the geometric sum of the remainders:
    --     `b (N+m+1) + c N ≤ b N + 2 * c (N+m)`.
    have hB : ∀ m, B x y z (N + m + 1) + Cc x y z N ≤
        B x y z N + 2 * Cc x y z (N + m) := by
      intro m
      induction m with
      | zero =>
        have h := B_succ x y z N
        simp only [Nat.add_zero]
        omega
      | succ m ih =>
        have hbs := B_succ x y z (N + m + 1)
        have hidx : N + (m + 1) = N + m + 1 := by omega
        have hd : 2 * Cc x y z (N + m) ≤ Cc x y z (N + m + 1) :=
          hdbl (N + m) (Nat.le_add_right N m)
        rw [hidx]
        omega
    -- (c) Hence `c n < b N` at every index `n ≥ N+1`.
    have hsmall : ∀ m, Cc x y z (N + m + 1) < B x y z N := by
      intro m
      have hP := hB m
      have hp := hpos (N + m + 1)
      have hd : 2 * Cc x y z (N + m) ≤ Cc x y z (N + m + 1) :=
        hdbl (N + m) (Nat.le_add_right N m)
      omega
    -- (d) But the geometric lower bound overtakes `b N`.
    have hbig : B x y z N < Cc x y z (N + B x y z N + 1) := by
      have hg := hgeom (B x y z N + 1)
      have hidx : N + (B x y z N + 1) = N + B x y z N + 1 := by omega
      rw [hidx] at hg
      have hpN : 0 < Cc x y z N := (hpos N).1
      calc
        B x y z N < 2 ^ (B x y z N) := Nat.lt_two_pow_self
        _ ≤ 2 ^ (B x y z N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        _ = 2 ^ (B x y z N + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (B x y z N + 1) * Cc x y z N :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hpN)
        _ ≤ Cc x y z (N + B x y z N + 1) := hg
    have hs := hsmall (B x y z N)
    omega
  have zero_defect : ∀ (x y z N : ℕ), 4 ≤ x →
      (∀ n, 0 < Cc x y z n ∧ 2 * Cc x y z n < B x y z n) →
      (∀ n, N ≤ n → A x y z n * A x y z n * Cc x y z n < B x y z (n + 1)) → False := by
    intro x y z N hx hpos hzero

    -- A vanishing defect makes the remainder exact, hence at least `16`-fold:
    -- `c_{n+1} = a_n^2 * c_n` and `a_n ≥ 4` by `growth`, so `2 c_n ≤ c_{n+1}`.
    apply doubling_bound x y z N hpos
    intro n hn
    have hmod : Cc x y z (n + 1) = A x y z n * A x y z n * Cc x y z n := by
      rw [Cc_succ]
      exact Nat.mod_eq_of_lt (hzero n hn)
    have h4 : 4 ≤ A x y z n := (growth x y z hx hpos n).1
    have h16 : 16 ≤ A x y z n * A x y z n := by nlinarith
    rw [hmod]
    exact le_trans (Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 16))
      (Nat.mul_le_mul_right _ h16)
  simp only [run, step]
  intro hx hpos hratio hgcd
  by_cases hdbl : ∃ N, ∀ n, N ≤ n → 2 * (run x y z n).2.2 ≤ (run x y z (n + 1)).2.2
  · obtain ⟨N, hN⟩ := hdbl
    exact doubling_bound x y z N hpos hN
  · by_cases hmono : ∃ N, ∀ n, N ≤ n → (run x y z n).2.2 ≤ (run x y z (n + 1)).2.2
    · exact h1 x y z hx hpos hratio hgcd hdbl hmono
    · exact h2 x y z hx hpos hratio hgcd hdbl hmono

end OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R2_H1_R2
