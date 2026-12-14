import OMAReductions.R_oeis_a279732_R1_H1_R1

-- Step oeis-a279732.R1.H1.R1.H1 of reduction oeis-a279732.R1.H1.R1.
-- The body below is the ACCEPTED step proof proofs/oeis-a279732.R1.H1.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_step_oeis_a279732_R1_H1); all credit for that proof goes to its author(s).
-- The step is proved in the tail from that proof's own lemmas.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Credit: @sashaMSU
-- The two-digit test and saturation lemma are from @minimumnz’s reduction.

/-!
The last two active digits form a finite greedy run at each stage.
A complete block uses lower digits 0 through b, where its triangular
sum fits the remaining lower capacity. The block count and the weighted
cost of its positive lower digits control the total upper capacity used.
-/

namespace FactorialGreedy

open OMA.S_oeis_a279732
open OMA.R_oeis_a279732_R1

private def tri (b : ℕ) : ℕ := b * (b + 1) / 2

private theorem tri_succ (b : ℕ) : tri (b + 1) = tri b + (b + 1) := by
  unfold tri
  rw [show (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun b => by rw [tri_succ]; omega

private theorem tri_ge (b : ℕ) : b ≤ tri b := by
  cases b with
  | zero => decide
  | succ b => rw [tri_succ]; omega

private theorem tri_add (q t : ℕ) : tri (q + t) = tri q + (tri t + q * t) := by
  induction t with
  | zero => simp [tri]
  | succ t ih =>
    rw [show q + (t + 1) = q + t + 1 by omega, tri_succ, tri_succ, ih]
    ring

private theorem split_tri (x : ℕ) : ∃ b u : ℕ, x = tri b + u ∧ u ≤ b := by
  induction x with
  | zero => exact ⟨0, 0, rfl, by decide⟩
  | succ x ih =>
    obtain ⟨b, u, he, hu⟩ := ih
    by_cases h : u < b
    · exact ⟨b, u + 1, by omega, by omega⟩
    · exact ⟨b + 1, 0, by rw [tri_succ]; omega, by omega⟩

private def term (i q d : ℕ) : ℕ := q * (i + 1).factorial + d * i.factorial

private theorem term_factor (i q d : ℕ) :
    term i q d = i.factorial * (q * (i + 1) + d) := by
  unfold term
  rw [Nat.factorial_succ]
  ring

private theorem digit_pair {i q d z : ℕ} (hd : d ≤ i)
    (hq : q ≤ i + 1) (hz : z < i.factorial) :
    fdigit (term i q d + z) i = d ∧ fdigit (term i q d + z) (i + 1) = q := by
  have hf := Nat.factorial_pos i
  have hf' := Nat.factorial_pos (i + 1)
  have hsmall : d * i.factorial + z < (i + 1).factorial := by
    rw [Nat.factorial_succ]
    calc
      d * i.factorial + z < (d + 1) * i.factorial := by rw [add_mul, one_mul]; omega
      _ ≤ (i + 1) * i.factorial := Nat.mul_le_mul_right _ (by omega)
  constructor
  · unfold fdigit
    rw [term_factor, Nat.add_comm, Nat.add_mul_div_left _ _ hf, Nat.div_eq_of_lt hz,
      zero_add]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show d < i + 1 by omega)]
  · unfold fdigit term
    rw [show q * (i + 1).factorial + d * i.factorial + z =
      (d * i.factorial + z) + (i + 1).factorial * q by ring,
      Nat.add_mul_div_left _ _ hf', Nat.div_eq_of_lt hsmall, zero_add,
      Nat.mod_eq_of_lt (by omega)]

private theorem term_below {i q d : ℕ} (hd : d ≤ i) :
    term i q d < (q + 1) * (i + 1).factorial := by
  unfold term
  rw [add_mul, one_mul, add_lt_add_iff_left, Nat.factorial_succ]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)

private theorem sum_shape {i s spent x : ℕ} (hx : x ≤ i)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    s = term i spent (i - x) + (i.factorial - 1) := by
  have hf := Nat.factorial_pos i
  have hrest : (i - x) * i.factorial + x * i.factorial = i * i.factorial := by
    rw [← add_mul, Nat.sub_add_cancel hx]
  have hr : (spent + 1) * (i + 1).factorial =
      spent * (i + 1).factorial + i * i.factorial + i.factorial := by
    have he : (i + 1).factorial = i * i.factorial + i.factorial := by
      rw [Nat.factorial_succ, add_mul, one_mul]
    rw [add_mul, one_mul]
    omega
  unfold term
  omega

private theorem sum_divisible {i s spent x : ℕ}
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    i.factorial ∣ s + 1 := by
  have hd : i.factorial ∣ (spent + 1) * (i + 1).factorial :=
    (Nat.factorial_dvd_factorial (by omega)).trans (dvd_mul_left _ _)
  rw [← hs, Nat.add_right_comm] at hd
  exact (Nat.dvd_add_iff_left (dvd_mul_left i.factorial x)).mpr hd

private theorem term_legal {i s spent x q d : ℕ} (hi : 0 < i) (hx : x ≤ i)
    (hd : d ≤ x) (hq : spent + q ≤ i + 1)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    NoCarry s (term i q d) := by
  have hb : term i q d < (i + 2).factorial :=
    (term_below (hd.trans hx)).trans_le (by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega))
  apply (two_digit_test hi (sum_divisible hs) hb).mpr
  have hm := digit_pair (i := i) (q := q) (d := d) (z := 0) (hd.trans hx)
    (show q ≤ i + 1 by omega) (Nat.factorial_pos _)
  simp only [add_zero] at hm
  have hg := digit_pair (i := i) (q := spent) (d := i - x) (z := i.factorial - 1)
    (by omega) (by omega) (by have := Nat.factorial_pos i; omega)
  rw [sum_shape hx hs, hm.1, hm.2, hg.1, hg.2, term_factor]
  exact ⟨dvd_mul_right _ _, by omega, hq⟩

private theorem next_of_min {n m : ℕ} (hgt : (state n).1 < m)
    (hlegal : NoCarry (state n).2 m)
    (hmin : ∀ t : ℕ, (state n).1 < t → t < m → ¬ NoCarry (state n).2 t) :
    state (n + 1) = (m, (state n).2 + m) := by
  let candidates : Set ℕ := {t | (state n).1 < t ∧ NoCarry (state n).2 t}
  have hm : m ∈ candidates := ⟨hgt, hlegal⟩
  have hm0 : sInf candidates ≤ m := Nat.sInf_le hm
  have hs : sInf candidates ∈ candidates := Nat.sInf_mem ⟨m, hm⟩
  have he : sInf candidates = m := le_antisymm hm0
    (le_of_not_gt fun h => hmin _ hs.1 h hs.2)
  rw [state]
  change (sInf candidates, (state n).2 + sInf candidates) = _
  rw [he]

private theorem after_add {i s spent x q d : ℕ} (hd : d ≤ x)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    (s + term i q d) + (x - d) * i.factorial + 1 =
      (spent + q + 1) * (i + 1).factorial := by
  have hsub : (x - d) * i.factorial + d * i.factorial = x * i.factorial := by
    rw [← add_mul, Nat.sub_add_cancel hd]
  have hhigh : (spent + q + 1) * (i + 1).factorial =
      (spent + 1) * (i + 1).factorial + q * (i + 1).factorial := by ring
  unfold term
  omega

private theorem consecutive_gap {i s spent x q d m : ℕ}
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial)
    (hlo : term i q d < m) (hhi : m < term i q (d + 1)) : ¬ NoCarry s m := by
  intro hc
  obtain ⟨v, rfl⟩ := factorial_dvd_addend i s m (sum_divisible hs) hc
  rw [term_factor] at hlo hhi
  have h₀ := Nat.lt_of_mul_lt_mul_left hlo
  have h₁ := Nat.lt_of_mul_lt_mul_left hhi
  omega

private theorem block_gap {i s spent x p q b m : ℕ} (hi : 0 < i)
    (hx : x ≤ b) (hb : b ≤ i) (hq : q ≤ i + 1) (hh : spent ≤ i + 1)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial)
    (hp : term i q b ≤ p) (hlo : p < m) (hhi : m < (q + 1) * (i + 1).factorial) :
    ¬ NoCarry s m := by
  intro hc
  obtain ⟨v, rfl⟩ := factorial_dvd_addend i s m (sum_divisible hs) hc
  rw [term_factor] at hp
  have h₀ := Nat.lt_of_mul_lt_mul_left (hp.trans_lt hlo)
  have hhigh : (q + 1) * (i + 1).factorial = i.factorial * ((q + 1) * (i + 1)) := by
    rw [Nat.factorial_succ]
    ring
  rw [hhigh] at hhi
  have h₁ := Nat.lt_of_mul_lt_mul_left hhi
  rw [add_mul, one_mul] at h₁
  obtain ⟨d, he⟩ : ∃ d : ℕ, v = q * (i + 1) + d ∧ b < d ∧ d ≤ i :=
    ⟨v - q * (i + 1), by omega, by omega, by omega⟩
  have hg := digit_pair (i := i) (q := spent) (d := i - x) (z := i.factorial - 1)
    (by omega) hh (by have := Nat.factorial_pos i; omega)
  have hm := digit_pair (i := i) (q := q) (d := d) (z := 0) he.2.2 hq
    (Nat.factorial_pos _)
  simp only [add_zero] at hm
  have failure := hc i hi
  have hmshape : i.factorial * v = term i q d := by rw [term_factor, he.1]
  rw [hmshape, sum_shape (hx.trans hb) hs, hg.1, hm.1] at failure
  omega

/-- The next block starts at the first multiple with leading digit q+1. -/
private structure Ready (i q spent x n : ℕ) : Prop where
  sum_eq : (state n).2 + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial
  last_ge : q * (i + 1).factorial ≤ (state n).1
  last_lt : (state n).1 < (q + 1) * (i + 1).factorial
  blocked : ∀ m : ℕ, (state n).1 < m → m < (q + 1) * (i + 1).factorial →
    ¬ NoCarry (state n).2 m

private theorem run_block {i q s x n b : ℕ} (hi : 0 < i) (hx : x ≤ i)
    (hr : Ready i q s x n) (htri : tri b ≤ x) (hrest : x - tri b ≤ b)
    (hcap : s + (q + 1) * (b + 1) ≤ i + 1) :
    Ready i (q + 1) (s + (q + 1) * (b + 1)) (x - tri b) (n + b + 1) := by
  have hb : b ≤ i := (tri_ge b).trans (htri.trans hx)
  have use_budget (d : ℕ) (hd : d ≤ b) : s + (q + 1) * (d + 1) ≤ i + 1 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) (by omega : d + 1 ≤ b + 1)) s).trans hcap
  have hlead : q + 1 ≤ i + 1 := by have := use_budget 0 (by omega); simp at this; omega
  have run (d : ℕ) (hd : d ≤ b) :
      (state (n + d + 1)).1 = term i (q + 1) d ∧
      (state (n + d + 1)).2 + (x - tri d) * i.factorial + 1 =
        (s + (q + 1) * (d + 1) + 1) * (i + 1).factorial := by
    induction d with
    | zero =>
      have hbudget : s + (q + 1) ≤ i + 1 := by simpa using use_budget 0 (by omega)
      have hnext := next_of_min (show (state n).1 < term i (q + 1) 0 by
        simpa [term] using hr.last_lt)
        (term_legal hi hx (Nat.zero_le x) hbudget hr.sum_eq)
        (fun m hgt hlt => hr.blocked m hgt (by simpa [term] using hlt))
      have hsum := after_add (q := q + 1) (Nat.zero_le x) hr.sum_eq
      simpa [tri, hnext, Nat.add_assoc] using hsum
    | succ d ih =>
      obtain ⟨hp, hs⟩ := ih (by omega)
      have hroom : d + 1 ≤ x - tri d := by
        have he := (tri_mono hd).trans htri
        rw [tri_succ] at he
        omega
      have hbudget : s + (q + 1) * (d + 1) + (q + 1) ≤ i + 1 := by
        simpa only [Nat.mul_succ, Nat.add_assoc] using use_budget (d + 1) hd
      have increase : (state (n + d + 1)).1 < term i (q + 1) (d + 1) := by
        rw [hp, term_factor, term_factor]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos _)
      have hnext := next_of_min increase
        (term_legal hi (by omega) hroom hbudget hs)
        (fun m hgt hlt => consecutive_gap hs (hp ▸ hgt) hlt)
      rw [show n + (d + 1) + 1 = (n + d + 1) + 1 by omega, hnext]
      refine ⟨rfl, ?_⟩
      have hsum := after_add (q := q + 1) hroom hs
      simpa only [tri_succ, Nat.sub_sub, Nat.mul_succ, Nat.add_assoc] using hsum
  obtain ⟨hfinal, hsum⟩ := run b le_rfl
  refine ⟨hsum, ?_, ?_, ?_⟩
  · rw [hfinal]
    exact Nat.le_add_right _ _
  · rw [hfinal]
    exact term_below hb
  · intro m hgt hlt
    exact block_gap hi hrest hb hlead hcap hsum hfinal.ge hgt hlt


private inductive Plan : ℕ → ℕ → Prop
  | nil : Plan 0 0
  | cons {b u t : ℕ} (positive : 0 < b) (remainder : u ≤ b) (tail : Plan u t) :
      Plan (tri b + u) (t + 1)

private theorem plan_exists (x : ℕ) : ∃ t : ℕ, Plan x t := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨0, Plan.nil⟩
    obtain ⟨b, u, he, hu⟩ := split_tri x
    have hb : 0 < b := by
      by_contra! hb
      interval_cases b
      simp [tri] at he
      omega
    have hu' : u < x := by have := tri_ge b; omega
    obtain ⟨t, hp⟩ := ih u hu'
    rw [he]
    exact ⟨t + 1, Plan.cons hb hu hp⟩

private def Costs (A C : ℕ → ℕ) : Prop :=
  ∀ b u : ℕ, 0 < b → u ≤ b →
    A (tri b + u) = b + A u ∧ C (tri b + u) = b + C u + A u

private theorem plan_counts {A C : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0)
    (rule : Costs A C) {x t : ℕ} (p : Plan x t) :
    t ≤ x ∧ A x ≤ x ∧ C x ≤ tri x := by
  induction p with
  | nil => simp [hA, hC, tri]
  | @cons b u t hb hu p ih =>
    obtain ⟨hp, ha, hc⟩ := ih
    have ht := tri_ge b
    have hsum : 1 ≤ tri b + u := by omega
    have hmon := tri_mono (show u ≤ tri b + u - 1 by omega)
    have he := tri_succ (tri b + u - 1)
    rw [Nat.sub_add_cancel hsum] at he
    rw [(rule b u hb hu).1, (rule b u hb hu).2]
    exact ⟨by omega, by omega, by omega⟩

private theorem linear_budget (x : ℕ) (hx : 5 ≤ x) : 4 * x + 1 ≤ tri (x + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 5 + (d + 1) + 1 = (5 + d + 1) + 1 by omega, tri_succ]
    omega

private theorem plan_budget {A C : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0)
    (rule : Costs A C) (x : ℕ) : ∃ t : ℕ, Plan x t ∧ tri t + C x ≤ tri (x + 1) := by
  by_cases hx : x < 5
  · have p1 : Plan 1 1 := Plan.cons (b := 1) (by decide) (by decide) Plan.nil
    have a1 : A 1 = 1 := by simpa [tri, hA] using (rule 1 0 (by decide) (by decide)).1
    have c1 : C 1 = 1 := by simpa [tri, hA, hC] using (rule 1 0 (by decide) (by decide)).2
    interval_cases x
    · exact ⟨0, Plan.nil, by norm_num [hC, tri]⟩
    · exact ⟨1, p1, by norm_num [c1, tri]⟩
    · refine ⟨2, Plan.cons (b := 1) (by decide) (by decide) p1, ?_⟩
      have hc2 : C 2 = 3 := by simpa [tri, a1, c1] using (rule 1 1 (by decide) (by decide)).2
      norm_num [hc2, tri]
    · refine ⟨1, Plan.cons (b := 2) (by decide) (by decide) Plan.nil, ?_⟩
      have hc3 : C 3 = 2 := by simpa [tri, hA, hC] using (rule 2 0 (by decide) (by decide)).2
      norm_num [hc3, tri]
    · refine ⟨2, Plan.cons (b := 2) (by decide) (by decide) p1, ?_⟩
      have hc4 : C 4 = 4 := by simpa [tri, a1, c1] using (rule 2 1 (by decide) (by decide)).2
      norm_num [hc4, tri]
  obtain ⟨t, p⟩ := plan_exists x
  refine ⟨t, p, ?_⟩
  cases p with
  | nil => omega
  | @cons b u t hb hu p =>
    obtain ⟨ht, ha, hc⟩ := plan_counts hA hC rule p
    have htr := tri_mono (show t + 1 ≤ u + 1 by omega)
    rw [tri_succ u] at htr
    have hu' := tri_mono hu
    have hb' := tri_ge b
    rw [(rule b u hb hu).2]
    exact (show tri (t + 1) + (b + C u + A u) ≤ 4 * (tri b + u) + 1 by omega).trans
      (linear_budget _ (by omega))

/-- Cost of the positive-lower-digit blocks, starting after leading digit q. -/
private def cost (A C : ℕ → ℕ) (q x t : ℕ) : ℕ := tri t + q * t + C x + q * A x

private theorem run_plan {A C : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0) (rule : Costs A C)
    {i x t : ℕ} (p : Plan x t) (hi : 0 < i) (hx : x ≤ i) {q s n : ℕ}
    (hr : Ready i q s x n) (hcap : s + cost A C q x t ≤ i + 1) :
    ∃ n' : ℕ, n + t ≤ n' ∧ Ready i (q + t) (s + cost A C q x t) 0 n' := by
  induction p generalizing q s n with
  | nil => exact ⟨n, by simp, by simpa [cost, hA, hC, tri] using hr⟩
  | @cons b u t hb hu p ih =>
    have hcost : cost A C q (tri b + u) (t + 1) =
        (q + 1) * (b + 1) + cost A C (q + 1) u t := by
      unfold cost
      rw [tri_succ, (rule b u hb hu).1, (rule b u hb hu).2]
      ring
    rw [hcost] at hcap
    have hnew := run_block hi hx hr (b := b) (by omega) (by omega) (by omega)
    have hrest : tri b + u - tri b = u := by omega
    rw [hrest] at hnew
    obtain ⟨n', hn', hnshape⟩ := ih (by omega : u ≤ i) hnew (by omega)
    refine ⟨n', by omega, ?_⟩
    rw [hcost, show q + (t + 1) = q + 1 + t by omega]
    simpa only [Nat.add_assoc] using hnshape

private theorem run_zeros {i q s n : ℕ} (hi : 0 < i) (hr : Ready i q s 0 n)
    (k : ℕ) (hcap : s + (tri k + q * k) ≤ i + 1) :
    Ready i (q + k) (s + (tri k + q * k)) 0 (n + k) := by
  induction k with
  | zero => simpa [tri] using hr
  | succ k ih =>
    have he : tri (k + 1) + q * (k + 1) = (tri k + q * k) + (q + k + 1) := by
      rw [tri_succ]
      ring
    rw [he] at hcap ⊢
    have hs := ih (by omega)
    have hstep := run_block (b := 0) hi (Nat.zero_le i) hs (by decide) (by decide)
      (by simpa only [zero_add, mul_one, Nat.add_assoc] using hcap)
    simpa only [tri, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, Nat.zero_add,
      Nat.mul_one, Nat.add_assoc, Nat.add_zero] using hstep


private theorem plan_zero {x t : ℕ} (p : Plan x t) (h : t = 0) : x = 0 := by
  cases p with
  | nil => rfl
  | cons => omega

/-- The first unused multiple of j! above the last term exceeds the remainder. -/
private structure EndStage (r : ℕ → ℕ) (j n h : ℕ) : Prop where
  index_le : j ≤ n
  remainder_le : r j ≤ h
  cost_le : tri h + r j ≤ j
  last_ge : h * j.factorial ≤ (state n).1
  last_lt : (state n).1 < (j + 1).factorial
  sum_eq : (state n).2 + r j * j.factorial + 1 = (j + 1).factorial

private theorem start_state : state 1 = (1, 1) := by
  have hzero : state 0 = (0, 0) := rfl
  have allowed : NoCarry (state 0).2 1 := by
    rw [hzero]
    intro i hi
    simp only [fdigit, Nat.zero_div, Nat.zero_mod, zero_add]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have first := next_of_min (n := 0) (m := 1) (by rw [hzero]; decide) allowed
    (fun t hgt hlt => by rw [hzero] at hgt; omega)
  simpa only [hzero, zero_add] using first

private theorem advance_stage {A C r : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0)
    (rule : Costs A C) {i n prev h : ℕ} (hi : 0 < i) (previous : EndStage r i n prev)
    (he : i + 1 = tri h + C (r i) + r (i + 1)) (hrem : r (i + 1) ≤ h) :
    ∃ n', EndStage r (i + 1) n' h := by
  have hprev := tri_ge prev
  have hprev_le : prev ≤ i := by have := previous.cost_le; omega
  have hx : r i ≤ i := previous.remainder_le.trans hprev_le
  have hstart : Ready i 0 0 (r i) n := by
    refine ⟨by simpa using previous.sum_eq, by simp, by simpa using previous.last_lt, ?_⟩
    intro m hm hlt
    exact block_gap (q := 0) (spent := 0) hi previous.remainder_le hprev_le (by omega)
      (by omega) (by simpa using previous.sum_eq)
      (by simpa [term] using previous.last_ge) hm hlt
  obtain ⟨t, hp, hc⟩ := plan_budget hA hC rule (r i)
  have hbudget : tri t + C (r i) ≤ i + 1 := by
    apply hc.trans
    rw [tri_succ]
    have hmon := tri_mono previous.remainder_le
    have hprev := previous.cost_le
    omega
  have ht : t ≤ h := by
    by_contra! hlt
    have hmon := tri_mono (show h + 1 ≤ t by omega)
    rw [tri_succ] at hmon
    omega
  have hpos : 0 < h := by
    by_contra! hle
    have hh : h = 0 := by omega
    have hzero := plan_zero hp (show t = 0 by omega)
    rw [hzero, hC, hh] at he
    simp [tri] at he
    omega
  have hle : h ≤ i + 1 := by have := tri_ge h; omega
  obtain ⟨m, hm, hspent⟩ := run_plan hA hC rule hp hi hx hstart (by simpa [cost] using hbudget)
  simp only [zero_add] at hspent
  let k := h - t
  have hk : h = t + k := by dsimp [k]; omega
  have hcost : cost A C 0 (r i) t + (tri k + t * k) = tri h + C (r i) := by
    rw [hk, tri_add]
    simp only [cost, zero_mul, add_zero]
    ring
  have hcap : cost A C 0 (r i) t + (tri k + t * k) ≤ i + 1 := by rw [hcost]; omega
  have hdone := run_zeros hi hspent k hcap
  rw [hcost, ← hk] at hdone
  refine ⟨m + k, ?_⟩
  refine ⟨?_, hrem, by omega, hdone.last_ge, ?_, ?_⟩
  · have hin := previous.index_le
    omega
  · apply hdone.last_lt.trans_le
    rw [Nat.factorial_succ (i + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hf := hdone.sum_eq
    simp only [zero_mul, add_zero] at hf
    calc
      (state (m + k)).2 + r (i + 1) * (i + 1).factorial + 1 =
          ((state (m + k)).2 + 1) + r (i + 1) * (i + 1).factorial := by ring
      _ = (tri h + C (r i) + 1) * (i + 1).factorial + r (i + 1) * (i + 1).factorial := by
        rw [hf]
      _ = (i + 1 + 1).factorial := by
        rw [← add_mul, Nat.factorial_succ]
        congr 1
        omega

private theorem realize : H1 := by
  intro A C r hA hC hr rule steps j hj
  have rule' : Costs A C := rule
  have all_stages (i : ℕ) : ∃ n h, EndStage r (i + 1) n h := by
    induction i with
    | zero =>
      obtain ⟨h, he, hb⟩ := steps 0
      change 1 = tri h + C (r 0) + r 1 at he
      rw [hr, hC, add_zero] at he
      have htri := tri_ge h
      have hh : h = 1 := by
        by_cases hz : h = 0
        · have hbad : r 1 ≤ 0 := by simpa [hz] using hb
          have hbad' : 1 = r 1 := by simpa [hz, tri] using he
          omega
        · omega
      have hr1 : r 1 = 0 := by
        rw [hh] at he
        norm_num [tri] at he
        omega
      refine ⟨1, 1, ?_⟩
      constructor <;> norm_num [hr1, tri, start_state]
    | succ i ih =>
      obtain ⟨n, previous, hn⟩ := ih
      obtain ⟨h, he, hrem⟩ := steps (i + 1)
      obtain ⟨n', hn'⟩ := advance_stage hA hC rule' (by omega : 0 < i + 1) hn he hrem
      exact ⟨n', h, hn'⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨n, h, hn⟩ := all_stages i
  exact ⟨n, hn.index_le, hn.sum_eq⟩

end FactorialGreedy

theorem oma_step_oeis_a279732_R1_H1 : OMA.R_oeis_a279732_R1.H1 := FactorialGreedy.realize

/-! ### Step oeis-a279732.R1.H1.R1.H1: one explicit stage of the greedy process

The vendored proof above builds, for every stage `i + 1`, an end-of-stage index `n`
(`EndStage`, whose `sum_eq` is the saturated equality `partialSum n + r (i+1) * (i+1)! + 1
= (i+2)!`). Since the greedy partial sums are strictly increasing, the index of the
next saturated equality lies strictly after any index with the current one, and the
difference of the two saturated equalities is the displayed increment. -/

namespace FactorialGreedy

open OMA.S_oeis_a279732
open OMA.R_oeis_a279732_R1

/-- Every stage `i + 1` has an end-of-stage index: the stage induction of `realize`,
stated as a standalone lemma (the proof text is that of `realize`). -/
private theorem stages_exist {A C r : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0) (hr : r 0 = 0)
    (rule' : Costs A C)
    (steps : ∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) (i : ℕ) : ∃ n h, EndStage r (i + 1) n h := by
  induction i with
  | zero =>
    obtain ⟨h, he, hb⟩ := steps 0
    change 1 = tri h + C (r 0) + r 1 at he
    rw [hr, hC, add_zero] at he
    have htri := tri_ge h
    have hh : h = 1 := by
      by_cases hz : h = 0
      · have hbad : r 1 ≤ 0 := by simpa [hz] using hb
        have hbad' : 1 = r 1 := by simpa [hz, tri] using he
        omega
      · omega
    have hr1 : r 1 = 0 := by
      rw [hh] at he
      norm_num [tri] at he
      omega
    refine ⟨1, 1, ?_⟩
    constructor <;> norm_num [hr1, tri, start_state]
  | succ i ih =>
    obtain ⟨n, previous, hn⟩ := ih
    obtain ⟨h, he, hrem⟩ := steps (i + 1)
    obtain ⟨n', hn'⟩ := advance_stage hA hC rule' (by omega : 0 < i + 1) hn he hrem
    exact ⟨n', h, hn'⟩

/-- Some legal term always lies above the last term: a multiple of a large factorial. -/
private theorem exists_legal (p s : ℕ) : ∃ m : ℕ, p < m ∧ NoCarry s m := by
  refine ⟨(s + 1).factorial * (p + 1), ?_, ?_⟩
  · have h1 : 1 * (p + 1) ≤ (s + 1).factorial * (p + 1) :=
      Nat.mul_le_mul_right _ (by have := Nat.factorial_pos (s + 1); omega)
    omega
  · intro i hi
    by_cases hle : i + 1 ≤ s + 1
    · have hz : fdigit ((s + 1).factorial * (p + 1)) i = 0 :=
        OMA.R_oeis_a279732_R1.zero_digit
          (dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hle) _)
      rw [hz, Nat.add_zero]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    · have hs : s < i.factorial := lt_of_lt_of_le (by omega) (Nat.self_le_factorial i)
      have hz : fdigit s i = 0 := by simp [fdigit, Nat.div_eq_of_lt hs]
      rw [hz, Nat.zero_add]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

/-- The greedy partial sum strictly increases at every step. -/
private theorem state_snd_lt_succ (n : ℕ) : (state n).2 < (state (n + 1)).2 := by
  obtain ⟨m0, hm0⟩ := exists_legal (state n).1 (state n).2
  let S : Set ℕ := {t | (state n).1 < t ∧ NoCarry (state n).2 t}
  have hm0S : m0 ∈ S := ⟨hm0.1, hm0.2⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨m0, hm0S⟩
  have hgt : (state n).1 < sInf S := hmem.1
  have hlegal : NoCarry (state n).2 (sInf S) := hmem.2
  have hmin : ∀ t : ℕ, (state n).1 < t → t < sInf S → ¬ NoCarry (state n).2 t := by
    intro t ht hlt hc
    have hle : sInf S ≤ t := Nat.sInf_le (show t ∈ S from ⟨ht, hc⟩)
    omega
  have hnext := next_of_min hgt hlegal hmin
  have h2 : (state (n + 1)).2 = (state n).2 + sInf S := congrArg Prod.snd hnext
  omega

private theorem psum_strictMono : StrictMono partialSum :=
  strictMono_nat_of_lt_succ (fun n => state_snd_lt_succ n)

/-- Two consecutive saturated equalities differ by the displayed increment. -/
private theorem stage_arith (j T c r r' s s' : ℕ) (he : j + 1 = T + c + r')
    (hs : s + r * j.factorial + 1 = (j + 1).factorial)
    (hs' : s' + r' * (j + 1).factorial + 1 = (j + 1 + 1).factorial) :
    s' = s + ((T + c) * (j + 1) + r) * j.factorial ∧ (0 < T + c → s < s') := by
  have e1 : ((T + c) * (j + 1) + r) * j.factorial =
      (T + c) * (j + 1).factorial + r * j.factorial := by
    rw [Nat.factorial_succ j]
    ring
  have e2 : (j + 1 + 1).factorial = (j + 1).factorial + (T + c) * (j + 1).factorial +
      r' * (j + 1).factorial := by
    rw [Nat.factorial_succ (j + 1)]
    have h3 : j + 1 + 1 = 1 + (T + c) + r' := by omega
    rw [h3]
    ring
  rw [e1]
  refine ⟨by omega, fun hpos => ?_⟩
  have h4 : 1 * (j + 1).factorial ≤ (T + c) * (j + 1).factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have h5 := Nat.factorial_pos (j + 1)
  omega

/-- The one-stage greedy step `H1` of reduction oeis-a279732.R1.H1.R1. -/
private theorem stage_step : OMA.R_oeis_a279732_R1_H1_R1.H1 := by
  intro A C r hA hC hr rule hstep j n hsum
  have rule' : Costs A C := rule
  have hspec : j + 1 = Classical.choose (hstep j) * (Classical.choose (hstep j) + 1) / 2 +
      C (r j) + r (j + 1) ∧ r (j + 1) ≤ Classical.choose (hstep j) :=
    Classical.choose_spec (hstep j)
  obtain ⟨n', h', hn'⟩ := stages_exist hA hC hr rule' hstep j
  have hsum' : partialSum n' + r (j + 1) * (j + 1).factorial + 1 = (j + 1 + 1).factorial :=
    hn'.sum_eq
  have hTc : 0 < Classical.choose (hstep j) * (Classical.choose (hstep j) + 1) / 2 + C (r j) := by
    have he := hspec.1
    have hb := hspec.2
    have ht := tri_ge (Classical.choose (hstep j))
    unfold tri at ht
    omega
  have hres := stage_arith j (Classical.choose (hstep j) * (Classical.choose (hstep j) + 1) / 2)
    (C (r j)) (r j) (r (j + 1)) (partialSum n) (partialSum n') hspec.1 hsum hsum'
  refine ⟨n', psum_strictMono.lt_iff_lt.mp (hres.2 hTc), ?_⟩
  exact hres.1

end FactorialGreedy

theorem OMA.solution : OMA.R_oeis_a279732_R1_H1_R1.H1 := FactorialGreedy.stage_step
