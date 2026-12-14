import OMAReductions.R_oeis_a262922_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a262922.R1.H1.R1.H2.R1.H2 (proverK1q).
-- Everything below up to the final theorem is the merged proof proofs/oeis-a262922.R1.H1.lean
-- copied verbatim (credit to its authors: @Takagi-Masao, @yxchen-leo and the others named in it),
-- with its final theorem renamed from OMA.solution to OMA.rootSolution_a262922_R1H1.

/-!
# OEIS A262922: the reset-free branch (R1.H1)

For `R >= 4` and every positive initial value there is no quasi-periodic tail
in which every residue class grows; this file proves hypothesis `H1` of the
merged reduction `oeis-a262922.R1`.

The proof splits on the class increments `s n = a(n+T) - a n`:

* all increments are divisible by `T` (integral slopes): the exact word
  classification of the `d = 1` work (the `M <= 6` excursion analysis) forces
  a proportional class, contradicting positivity;
* some increment is not divisible by `T` (rational slopes): a deficient prime
  power `p^(e+1) | T` rescales the increments to `p`-units, five translated
  progressions collide at their four possible seeds, and the collision yields
  a shorter positive affine period.  Strong induction on `T` excludes this.

The second part is the period descent of @yxchen-leo (PR #224529); the first
part is the `d = 1` classification of the A262922 work.
-/


-- Step oeis-a262922.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- oeis-a262922.R1.H1.R1.H2.R1 (the integral-slope, `d = 1`, case of the
-- non-prime-power period of the reset-free branch of A262922).
-- Credit: @Takagi-Masao

/-!
Step `oeis-a262922.R1.H1.R1.H2.R1.H1` of A262922.

The step: the template data of the reset-free branch (a `T`-periodic slope word
`d : ℕ → Fin (6T+1)` with the `+T` / halving dynamics, an affine value
recurrence and positive slopes) is contradictory when every slope is a
multiple of `T` (integral slope, `d = 1`).

The proof is the exact word classification of the `d = 1` work: the slope word
is a cyclic block word with `M <= 6`; the fixed divisor of a proportional class
and the excursion decomposition force `e(T-1) = 0`, contradicting positivity.

The file is self-contained: the helper lemmas of the merged `R1` and `R2`
reductions are reproduced here because a step's file may import only its own
reduction.
-/


namespace A262922

open OMA.S_oeis_a262922

theorem affine_dvd_implies_proportional {a b c d N : ℕ} (hb : 0 < b)
    (h : ∀ k ≥ N, a + k * b ∣ c + k * d) : b * c = d * a := by
  let determinant := (b : ℤ) * c - (d : ℤ) * a
  let k := N + determinant.natAbs + 1
  have hk : N ≤ k := by dsimp [k]; omega
  have hcast : ((a : ℤ) + k * b) ∣ (c : ℤ) + k * d := by
    exact_mod_cast h k hk
  have hleft : ((a : ℤ) + k * b) ∣ determinant := by
    have h₁ := dvd_mul_of_dvd_right hcast (b : ℤ)
    have h₂ := dvd_mul_right ((a : ℤ) + k * b) (d : ℤ)
    have hdet : (b : ℤ) * ((c : ℤ) + k * d) - ((a : ℤ) + k * b) * d = determinant := by
      unfold determinant
      ring
    rw [← hdet]
    exact h₁.sub h₂
  have hnat : a + k * b ∣ determinant.natAbs := by
    have hdvd := Int.natAbs_dvd_natAbs.mpr hleft
    rw [show (a : ℤ) + k * b = ((a + k * b : ℕ) : ℤ) by push_cast; rfl] at hdvd
    simpa only [Int.natAbs_natCast] using hdvd
  by_contra hne
  have hd : determinant ≠ 0 := by
    intro hz
    exact hne (by exact_mod_cast sub_eq_zero.mp hz)
  have hlarge : determinant.natAbs < a + k * b := by
    have hmul := Nat.le_mul_of_pos_right k hb
    dsimp [k] at *
    omega
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)

theorem affine_lane_gcd_or_reset {a b c d n T R : ℕ}
    (hc : 0 < c) (hn : 0 < n)
    (hstep : ∀ k : ℕ, c + k * d =
      if (a + k * b).gcd (n + k * T) = 1
      then (a + k * b) + (n + k * T) + R
      else (a + k * b) / (a + k * b).gcd (n + k * T)) :
    (∃ g, ∀ k, (a + k * b).gcd (n + k * T) = g) ∨
    (0 < b ∧ d = 0 ∧ T * a = b * n) := by
  let g (k : ℕ) := (a + k * b).gcd (n + k * T)
  have gpos (k : ℕ) : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
  have divide (k : ℕ) (hk : g k ≠ 1) : a + k * b = (c + k * d) * g k := by
    have he := hstep k
    change c + k * d = if g k = 1 then _ else _ at he
    rw [if_neg hk] at he
    rw [he, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  by_cases hadd : d = b + T ∧ c = a + n + R
  · left
    refine ⟨1, fun k => ?_⟩
    by_contra hk
    have hg := gpos k
    have hmul := divide k hk
    have hle := Nat.le_mul_of_pos_right (c + k * d) hg
    obtain ⟨hd, hca⟩ := hadd
    nlinarith
  have add_unique (i j : ℕ) (hi : g i = 1) (hj : g j = 1) : i = j := by
    have add_eq (k : ℕ) (hk : g k = 1) :
        c + k * d = (a + k * b) + (n + k * T) + R := by
      have he := hstep k
      change c + k * d = if g k = 1 then _ else _ at he
      rwa [if_pos hk] at he
    have h₁ := add_eq i hi
    have h₂ := add_eq j hj
    have hmul : ((i : ℤ) - j) * ((d : ℤ) - b - T) = 0 := by
      zify at h₁ h₂
      linear_combination h₁ - h₂
    rcases mul_eq_zero.mp hmul with hz | hz
    · omega
    · have hd : d = b + T := by omega
      exact (hadd ⟨hd, by rw [hd] at h₁; nlinarith⟩).elim
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, g k ≠ 1 := by
    by_cases ha : ∃ i, g i = 1
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i + 1, fun k hk h => by have := add_unique i k hi h; omega⟩
    · exact ⟨0, fun k _ h => ha ⟨k, h⟩⟩
  by_cases hd : 0 < d
  · have hdet : d * a = b * c := affine_dvd_implies_proportional hd (N := N)
      (fun k hk => ⟨g k, divide k (hN k hk)⟩)
    have hgN := gpos N
    have hNne := hN N le_rfl
    have hNmul := divide N hNne
    have hcancel : (c + N * d) * (d * g N) = (c + N * d) * b := by
      linear_combination d * hNmul.symm + hdet
    have hfactor : d * g N = b := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    have hbase : a = c * g N := by
      rw [← hfactor] at hNmul
      nlinarith only [hNmul]
    left
    refine ⟨g N, fun k => ?_⟩
    have hx : a + k * b = (c + k * d) * g N := by rw [hbase, ← hfactor]; ring
    have hk : g k ≠ 1 := by
      intro hg
      have hr := hstep k
      change c + k * d = if g k = 1 then _ else _ at hr
      rw [if_pos hg] at hr
      have hle := Nat.le_mul_of_pos_right (c + k * d) hgN
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) ((divide k hk).symm.trans hx)
  · have hd0 : d = 0 := by omega
    by_cases hb : 0 < b
    · right
      refine ⟨hb, hd0, ?_⟩
      have hdiv (k : ℕ) (hk : N ≤ k) : a + k * b ∣ c * n + k * (c * T) := by
        have he := divide k (hN k hk)
        simp only [hd0, mul_zero, add_zero] at he
        rw [he, show c * n + k * (c * T) = c * (n + k * T) by ring]
        exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right _ _)
      have hz := affine_dvd_implies_proportional hb hdiv
      have hcancel : c * (T * a) = c * (b * n) := by linear_combination -hz
      exact Nat.eq_of_mul_eq_mul_left hc hcancel
    · have hb0 : b = 0 := by omega
      left
      refine ⟨g N, fun k => ?_⟩
      have hx : a = c * g N := by
        simpa [hb0, hd0] using divide N (hN N le_rfl)
      have hk : g k ≠ 1 := by
        intro hg
        have hr := hstep k
        change c + k * d = if g k = 1 then _ else _ at hr
        rw [if_pos hg, hb0, hd0] at hr
        have hle := Nat.le_mul_of_pos_right c (gpos N)
        omega
      have hh : a = c * g k := by simpa [hb0, hd0] using divide k hk
      exact Nat.eq_of_mul_eq_mul_left hc (hh.symm.trans hx)

theorem affine_of_second_differences {a : ℕ → ℕ} {T N x : ℕ}
    (h : ∀ n ≥ N, a (n + 2 * T) + a n = 2 * a (n + T)) (hx : N ≤ x) :
    ∀ k : ℕ, a (x + k * T) = a x + k * (a (x + T) - a x) := by
  have iter (k : ℕ) :
      (a (x + k * T) : ℤ) = a x + (k : ℤ) * ((a (x + T) : ℤ) - a x) := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k hk hk1 =>
      have he := h (x + k * T) (by omega)
      rw [show x + k * T + T = x + (k + 1) * T by ring,
        show x + k * T + 2 * T = x + (k + 2) * T by ring] at he
      zify at he
      push_cast at hk1 ⊢
      linarith
  have hmono : a x ≤ a (x + T) := by
    by_contra! hlt
    have hneg : (a (x + T) : ℤ) - a x ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hneg (show 0 ≤ (a x + 1 : ℤ) by positivity)
    have hk := iter (a x + 1)
    push_cast at hk
    have hpos : (0 : ℤ) ≤ a (x + (a x + 1) * T) := by positivity
    linarith
  intro k
  have hk := iter k
  rw [← Nat.cast_sub hmono] at hk
  exact_mod_cast hk

theorem fixed_gcd_int {a b n T g : ℕ}
    (hg : 0 < g) (h : ∀ k : ℕ, (a + k * b).gcd (n + k * T) = g) (k : ℤ) :
    ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T) = g := by
  have fixed (j : ℕ) :
      (g : ℤ) ∣ (a : ℤ) + j * b ∧ (g : ℤ) ∣ (n : ℤ) + j * T := by
    exact ⟨by exact_mod_cast (h j ▸ Nat.gcd_dvd_left (a + j * b) (n + j * T)),
      by exact_mod_cast (h j ▸ Nat.gcd_dvd_right (a + j * b) (n + j * T))⟩
  have h0 := fixed 0
  have h1 := fixed 1
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  simp only [Nat.cast_one, one_mul] at h1
  have hb : (g : ℤ) ∣ (b : ℤ) := by
    simpa using h1.1.sub h0.1
  have hT : (g : ℤ) ∣ (T : ℤ) := by
    simpa using h1.2.sub h0.2
  let d := ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T)
  change d = g
  apply Nat.dvd_antisymm _ (Int.dvd_gcd
    (h0.1.add (dvd_mul_of_dvd_right hb k)) (h0.2.add (dvd_mul_of_dvd_right hT k)))
  have lift (c : ℕ) (hc : 0 < c) (hA : (c : ℤ) ∣ (a : ℤ) + k * b)
      (hB : (c : ℤ) ∣ (n : ℤ) + k * T) : c ∣ g := by
    let j := (k + (c : ℤ) * (k.natAbs + 1)).toNat
    have hcast : (j : ℤ) = k + (c : ℤ) * (k.natAbs + 1) := by
      apply Int.toNat_of_nonneg
      have hkg : -(k.natAbs : ℤ) ≤ k := by rcases Int.natAbs_eq k with h' | h' <;> omega
      have hle := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ c by omega)
        (show (0 : ℤ) ≤ k.natAbs + 1 by positivity)
      linarith
    rw [← h j]
    apply Nat.dvd_gcd
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (a : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * b =
        ((a : ℤ) + k * b) + (c : ℤ) * ((k.natAbs + 1) * b) by ring]
      exact hA.add (dvd_mul_right _ _)
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (n : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * T =
        ((n : ℤ) + k * T) + (c : ℤ) * ((k.natAbs + 1) * T) by ring]
      exact hB.add (dvd_mul_right _ _)
  have hA : (d : ℤ) ∣ (a : ℤ) + k * b := Int.gcd_dvd_left _ _
  have hB : (d : ℤ) ∣ (n : ℤ) + k * T := Int.gcd_dvd_right _ _
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_dvd_iff] at hA hB
    have hh := lift (g + 1) (by omega)
      (by rw [hA]; exact dvd_zero _) (by rw [hB]; exact dvd_zero _)
    have := Nat.le_of_dvd hg hh
    omega
  · exact lift d (Nat.pos_of_ne_zero hd) hA hB

theorem affine_step_at_origin {a b c d m T K R : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hKT : 0 < K * T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let v := (a : ℤ) - (K : ℤ) * b
    let w := (c : ℤ) - (K : ℤ) * d
    let g := v.gcd (m : ℤ)
    0 < g ∧
      ((g = 1 ∧ w = v + m + R ∧ d = b + T) ∨
       (g ≠ 1 ∧ w * g = v ∧ d * g = b)) := by
  let v := (a : ℤ) - (K : ℤ) * b
  let w := (c : ℤ) - (K : ℤ) * d
  change 0 < v.gcd (m : ℤ) ∧ _
  obtain ⟨g, hg⟩ | hn :=
    affine_lane_gcd_or_reset hc (by omega : 0 < K * T + m) h
  · have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    have hgv : v.gcd (m : ℤ) = g := by
      have hg' := fixed_gcd_int hpos hg (-(K : ℤ))
      push_cast at hg'
      rw [show (K : ℤ) * T + m + -↑K * T = (m : ℤ) by ring] at hg'
      simpa [v, sub_eq_add_neg] using hg'
    rw [hgv]
    refine ⟨hpos, ?_⟩
    by_cases hg1 : g = 1
    · have h0 := h 0
      have h1 := h 1
      rw [if_pos ((hg 0).trans hg1)] at h0
      rw [if_pos ((hg 1).trans hg1)] at h1
      simp at h0 h1
      have he : d = b + T := by omega
      refine Or.inl ⟨hg1, ?_, he⟩
      rw [he]
      push_cast
      have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
      linarith
    · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
        have he := h k
        rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
        have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
        rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
      have h0 : c * g = a := by simpa using mul 0
      have h1 : (c + d) * g = a + b := by simpa using mul 1
      have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
      refine Or.inr ⟨hg1, ?_, he⟩
      rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · omega

end A262922

namespace D1



/-!
# The `d = 1` case of OEIS A262922 — setup and excursion classification

Formalisation of the `d = 1` branch (A262922 work, EXCURSIONS sections 38–40).

An excursion is a list of steps of the common-denominator walk that starts at
`alpha = 1`, returns to `1`, never visits `1` in between, stays in `[1,5]`, and
has no four consecutive additions.  A step list is *compatible* when the class
congruences of its divides are solvable.  The main result of this file is that
the compatible excursions are exactly `S1, S2, S3, S6, S5`.
-/


/-- A step of the `d = 1` walk: an addition, or a division by `g ≥ 2`. -/
inductive Step where
  | add : Step
  | div (g : ℕ) : Step
  deriving DecidableEq, Repr, Inhabited

open Step

set_option maxHeartbeats 1000000 in
/-- The next value of a legal step, or `none`. -/
def nxt (a : ℕ) : Step → Option ℕ
  | add => if a + 1 ≤ 5 then some (a + 1) else none
  | div g => if 1 < g ∧ g ∣ a then some (a / g) else none

set_option maxHeartbeats 1000000 in
/-- Run a list of steps from a starting value. -/
def run (a : ℕ) : List Step → Option ℕ
  | [] => some a
  | s :: rest => (nxt a s).bind fun b => run b rest

@[simp] theorem run_nil (a : ℕ) : run a [] = some a := rfl

set_option maxHeartbeats 1000000 in
theorem run_cons (a : ℕ) (s : Step) (rest : List Step) :
    run a (s :: rest) = (nxt a s).bind fun b => run b rest := rfl

set_option maxHeartbeats 1000000 in
theorem run_cons_some {a b : ℕ} {s : Step} {rest : List Step}
    (h : nxt a s = some b) : run a (s :: rest) = run b rest := by
  rw [run_cons, h]; rfl

set_option maxHeartbeats 1000000 in
theorem run_cons_none {a : ℕ} {s : Step} {rest : List Step}
    (h : nxt a s = none) : run a (s :: rest) = none := by
  rw [run_cons, h]; rfl

set_option maxHeartbeats 1000000 in
/-- The divides of a list of steps, as `(g, offset)` pairs. -/
def divides : List Step → List (ℕ × ℕ)
  | [] => []
  | s :: rest =>
      (match s with
       | add => []
       | div g => [(g, 0)]) ++ (divides rest).map (fun q => (q.1, q.2 + 1))

set_option maxHeartbeats 1000000 in
/-- `p` satisfies the class congruences of `E`. -/
def CompatibleAt (p : ℕ) (E : List Step) : Prop :=
  ∀ q ∈ divides E, (p + q.2 + 2) % q.1 = 0

set_option maxHeartbeats 1000000 in
/-- `E` is compatible if some start position in `[0,60)` works.  The possible
divisors are `2,3,4,5,6`, so `60` is a common multiple and the bound is
harmless. -/
def Compatible (E : List Step) : Prop := ∃ p : ℕ, CompatibleAt p E

set_option maxHeartbeats 1000000 in
/-- The walk never visits `1` in its interior: every proper nonempty prefix
does not end at `1`. -/
def NoInteriorOne (E : List Step) : Prop :=
  ∀ i, 0 < i → i < E.length → run 1 (E.take i) ≠ some 1

set_option maxHeartbeats 1000000 in
/-- No four consecutive additions. -/
def NoFourAdds (E : List Step) : Prop :=
  ∀ i, i + 3 < E.length →
    ¬ (E[i]? = some add ∧ E[i+1]? = some add ∧ E[i+2]? = some add ∧ E[i+3]? = some add)

set_option maxHeartbeats 1000000 in
/-- An excursion (of positive length). -/
def IsExcursion (E : List Step) : Prop :=
  0 < E.length ∧ run 1 E = some 1 ∧ NoInteriorOne E ∧ NoFourAdds E

set_option maxHeartbeats 1000000 in
/-- The five compatible excursions. -/
def S1 : List Step := [add, div 2]
set_option maxHeartbeats 1000000 in
def S2 : List Step := [add, add, div 3]
set_option maxHeartbeats 1000000 in
def S3 : List Step := [add, add, add, div 4]
set_option maxHeartbeats 1000000 in
def S6 : List Step := [add, add, add, div 2, add, div 3]
set_option maxHeartbeats 1000000 in
def S5 : List Step := [add, add, add, div 2, add, add, add, div 5]

-- Basic checks that the five lists are excursions.

example : run 1 S1 = some 1 := by decide
example : run 1 S2 = some 1 := by decide
example : run 1 S3 = some 1 := by decide
example : run 1 S6 = some 1 := by decide
example : run 1 S5 = some 1 := by decide

example : divides S1 = [(2, 1)] := by decide
example : divides S2 = [(3, 2)] := by decide
example : divides S3 = [(4, 3)] := by decide
example : divides S6 = [(2, 3), (3, 5)] := by decide
example : divides S5 = [(2, 3), (5, 7)] := by decide

/-! ## Membership of a divide in `divides` -/

set_option maxHeartbeats 1000000 in
theorem mem_divides_cons_self {g : ℕ} {rest : List Step} :
    (g, 0) ∈ divides (div g :: rest) := by
  unfold divides
  simp

set_option maxHeartbeats 1000000 in
theorem mem_divides_cons_tail {g : ℕ} {rest : List Step} {q : ℕ × ℕ}
    (h : q ∈ divides rest) : (q.1, q.2 + 1) ∈ divides (div g :: rest) := by
  unfold divides
  simp [h]

set_option maxHeartbeats 1000000 in
theorem mem_divides_cons_tail_add {rest : List Step} {q : ℕ × ℕ}
    (h : q ∈ divides rest) : (q.1, q.2 + 1) ∈ divides (add :: rest) := by
  unfold divides
  simp [h]

set_option maxHeartbeats 1000000 in
/-- A divide at position `i` gives the pair `(g, i)` in `divides`. -/
theorem divides_get {E : List Step} {i : ℕ} {g : ℕ} (h : E[i]? = some (div g)) :
    (g, i) ∈ divides E := by
  induction E generalizing i with
  | nil => simp at h
  | cons s rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact mem_divides_cons_self
      | succ i =>
          cases s with
          | add =>
              simp only [List.getElem?_cons_succ] at h
              exact mem_divides_cons_tail_add (ih h)
          | div g' =>
              simp only [List.getElem?_cons_succ] at h
              exact mem_divides_cons_tail (ih h)

/-! ## The parity lemmas -/

set_option maxHeartbeats 1000000 in
/-- Two divisions by `2` at offsets of different parity make the word
incompatible. -/
theorem incompatible_two_D2 {E : List Step} {i j : ℕ}
    (hi : E[i]? = some (div 2)) (hj : E[j]? = some (div 2))
    (hij : i % 2 ≠ j % 2) : ¬ Compatible E := by
  rintro ⟨p, hp⟩
  have h1 := hp (2, i) (divides_get hi)
  have h2 := hp (2, j) (divides_get hj)
  simp only at h1 h2
  omega

set_option maxHeartbeats 1000000 in
/-- A division by `2` at `i` and a division by `4` at `j`, with `i` and `j` of
different parity, make the word incompatible. -/
theorem incompatible_D2_D4 {E : List Step} {i j : ℕ}
    (hi : E[i]? = some (div 2)) (hj : E[j]? = some (div 4))
    (hij : i % 2 ≠ j % 2) : ¬ Compatible E := by
  rintro ⟨p, hp⟩
  have h1 := hp (2, i) (divides_get hi)
  have h2 := hp (4, j) (divides_get hj)
  simp only at h1 h2
  omega

/-! ## Step values at small slopes -/

@[simp] theorem nxt_1_add : nxt 1 add = some 2 := by decide

set_option maxHeartbeats 1000000 in
theorem nxt_1_div (g : ℕ) : nxt 1 (div g) = none := by
  have h : ¬ (1 < g ∧ g ∣ 1) := by
    rintro ⟨h1, h2⟩
    have : g = 1 := Nat.dvd_one.mp h2
    omega
  show (if 1 < g ∧ g ∣ 1 then some (1 / g) else none) = none
  rw [if_neg h]

@[simp] theorem nxt_2_add : nxt 2 add = some 3 := by decide
@[simp] theorem nxt_2_div_two : nxt 2 (div 2) = some 1 := by decide

set_option maxHeartbeats 1000000 in
theorem nxt_2_div (g : ℕ) (h : g ≠ 2) : nxt 2 (div g) = none := by
  have hh : ¬ (1 < g ∧ g ∣ 2) := by
    rintro ⟨h1, h2⟩
    have hle : g ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    interval_cases g <;> omega
  show (if 1 < g ∧ g ∣ 2 then some (2 / g) else none) = none
  rw [if_neg hh]

@[simp] theorem nxt_3_add : nxt 3 add = some 4 := by decide
@[simp] theorem nxt_3_div_three : nxt 3 (div 3) = some 1 := by decide

set_option maxHeartbeats 1000000 in
theorem nxt_3_div (g : ℕ) (h : g ≠ 3) : nxt 3 (div g) = none := by
  have hh : ¬ (1 < g ∧ g ∣ 3) := by
    rintro ⟨h1, h2⟩
    have hle : g ≤ 3 := Nat.le_of_dvd (by norm_num) h2
    interval_cases g <;> omega
  show (if 1 < g ∧ g ∣ 3 then some (3 / g) else none) = none
  rw [if_neg hh]

@[simp] theorem nxt_4_add : nxt 4 add = some 5 := by decide
@[simp] theorem nxt_4_div_two : nxt 4 (div 2) = some 2 := by decide
@[simp] theorem nxt_4_div_four : nxt 4 (div 4) = some 1 := by decide

set_option maxHeartbeats 1000000 in
theorem nxt_4_div (g : ℕ) (h : g ≠ 2) (h' : g ≠ 4) : nxt 4 (div g) = none := by
  have hh : ¬ (1 < g ∧ g ∣ 4) := by
    rintro ⟨h1, h2⟩
    have hle : g ≤ 4 := Nat.le_of_dvd (by norm_num) h2
    interval_cases g <;> omega
  show (if 1 < g ∧ g ∣ 4 then some (4 / g) else none) = none
  rw [if_neg hh]

@[simp] theorem nxt_5_add : nxt 5 add = none := by decide
@[simp] theorem nxt_5_div_five : nxt 5 (div 5) = some 1 := by decide

set_option maxHeartbeats 1000000 in
theorem nxt_5_div (g : ℕ) (h : g ≠ 5) : nxt 5 (div g) = none := by
  have hh : ¬ (1 < g ∧ g ∣ 5) := by
    rintro ⟨h1, h2⟩
    have hle : g ≤ 5 := Nat.le_of_dvd (by norm_num) h2
    interval_cases g <;> omega
  show (if 1 < g ∧ g ∣ 5 then some (5 / g) else none) = none
  rw [if_neg hh]

/-! ## A prefix that returns to `1` must be the whole excursion -/

set_option maxHeartbeats 1000000 in
theorem excursion_prefix_end {E P R : List Step} (hE : NoInteriorOne E)
    (hP : 0 < P.length) (hE' : E = P ++ R) (hR : 0 < R.length)
    (hrun : run 1 P = some 1) : False := by
  have hlt : P.length < E.length := by
    rw [hE', List.length_append]; omega
  have h := hE P.length hP hlt
  rw [hE', List.take_left] at h
  exact h hrun

/-! ## The classification -/

set_option maxHeartbeats 1000000 in
/-- If a proper prefix of the excursion returns to `1`, the remaining list is
empty. -/
theorem rest_eq_nil {E P R : List Step} (hno1 : NoInteriorOne E) (hE' : E = P ++ R)
    (hP : 0 < P.length) (hrun : run 1 P = some 1) : R = [] := by
  cases R with
  | nil => rfl
  | cons h t =>
      exfalso
      exact excursion_prefix_end hno1 hP hE' (R := h :: t) (by simp) hrun

set_option maxHeartbeats 1000000 in
theorem excursion_classification (E : List Step) (hE : IsExcursion E) (hC : Compatible E) :
    E = S1 ∨ E = S2 ∨ E = S3 ∨ E = S6 ∨ E = S5 := by
  obtain ⟨hlen, hrun, hno1, h4⟩ := hE
  cases E with
  | nil => simp at hlen
  | cons s0 rest0 =>
    cases s0 with
    | div g =>
        rw [run_cons_none (nxt_1_div g)] at hrun
        simp at hrun
    | add =>
      rw [run_cons_some nxt_1_add] at hrun
      cases rest0 with
      | nil => simp at hrun
      | cons s1 rest1 =>
        cases s1 with
        | div g =>
            by_cases hg : g = 2
            · subst hg
              rw [run_cons_some nxt_2_div_two] at hrun
              have h := rest_eq_nil (E := add :: div 2 :: rest1) hno1 (P := [add, div 2]) (R := rest1) rfl (by decide) (by decide)
              subst h
              exact Or.inl rfl
            · rw [run_cons_none (nxt_2_div g hg)] at hrun
              simp at hrun
        | add =>
          rw [run_cons_some nxt_2_add] at hrun
          cases rest1 with
          | nil => simp at hrun
          | cons s2 rest2 =>
            cases s2 with
            | div g =>
                by_cases hg : g = 3
                · subst hg
                  rw [run_cons_some nxt_3_div_three] at hrun
                  have h := rest_eq_nil (E := add :: add :: div 3 :: rest2) hno1 (P := [add, add, div 3]) (R := rest2) rfl (by decide) (by decide)
                  subst h
                  exact Or.inr (Or.inl rfl)
                · rw [run_cons_none (nxt_3_div g hg)] at hrun
                  simp at hrun
            | add =>
              rw [run_cons_some nxt_3_add] at hrun
              cases rest2 with
              | nil => simp at hrun
              | cons s3 rest3 =>
                cases s3 with
                | add =>
                    rw [run_cons_some nxt_4_add] at hrun
                    cases rest3 with
                    | nil => simp at hrun
                    | cons s4 rest4 =>
                      cases s4 with
                      | add =>
                          rw [run_cons_none nxt_5_add] at hrun
                          simp at hrun
                      | div g =>
                          by_cases hg : g = 5
                          · subst hg
                            rw [run_cons_some nxt_5_div_five] at hrun
                            exfalso
                            exact h4 0 (by simp) (by simp)
                          · rw [run_cons_none (nxt_5_div g hg)] at hrun
                            simp at hrun
                | div g =>
                  by_cases hg2 : g = 2
                  · subst hg2
                    rw [run_cons_some nxt_4_div_two] at hrun
                    cases rest3 with
                    | nil => simp at hrun
                    | cons s4 rest4 =>
                      cases s4 with
                      | div g =>
                          by_cases hg : g = 2
                          · subst hg
                            rw [run_cons_some nxt_2_div_two] at hrun
                            have h := rest_eq_nil (E := add :: add :: add :: div 2 :: div 2 :: rest4) hno1 (P := [add, add, add, div 2, div 2]) (R := rest4) rfl (by decide) (by decide)
                            subst h
                            exfalso
                            exact incompatible_two_D2 (E := [add, add, add, div 2, div 2]) (i := 3) (j := 4) (by decide) (by decide) (by decide) hC
                          · rw [run_cons_none (nxt_2_div g hg)] at hrun
                            simp at hrun
                      | add =>
                        rw [run_cons_some nxt_2_add] at hrun
                        cases rest4 with
                        | nil => simp at hrun
                        | cons s5 rest5 =>
                          cases s5 with
                          | div g =>
                              by_cases hg : g = 3
                              · subst hg
                                rw [run_cons_some nxt_3_div_three] at hrun
                                have h := rest_eq_nil (E := add :: add :: add :: div 2 :: add :: div 3 :: rest5) hno1 (P := [add, add, add, div 2, add, div 3]) (R := rest5) rfl (by decide) (by decide)
                                subst h
                                exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · rw [run_cons_none (nxt_3_div g hg)] at hrun
                                simp at hrun
                          | add =>
                            rw [run_cons_some nxt_3_add] at hrun
                            cases rest5 with
                            | nil => simp at hrun
                            | cons s6 rest6 =>
                              cases s6 with
                              | add =>
                                  rw [run_cons_some nxt_4_add] at hrun
                                  cases rest6 with
                                  | nil => simp at hrun
                                  | cons s7 rest7 =>
                                    cases s7 with
                                    | add =>
                                        rw [run_cons_none nxt_5_add] at hrun
                                        simp at hrun
                                    | div g =>
                                        by_cases hg : g = 5
                                        · subst hg
                                          rw [run_cons_some nxt_5_div_five] at hrun
                                          have h := rest_eq_nil (E := add :: add :: add :: div 2 :: add :: add :: add :: div 5 :: rest7) hno1 (P := [add, add, add, div 2, add, add, add, div 5]) (R := rest7) rfl (by decide) (by decide)
                                          subst h
                                          exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                                        · rw [run_cons_none (nxt_5_div g hg)] at hrun
                                          simp at hrun
                              | div g =>
                                  by_cases hg2 : g = 2
                                  · subst hg2
                                    rw [run_cons_some nxt_4_div_two] at hrun
                                    exfalso
                                    exact incompatible_two_D2 (E := add :: add :: add :: div 2 :: add :: add :: div 2 :: rest6) (i := 3) (j := 6) (by simp) (by simp) (by decide) hC
                                  · by_cases hg4 : g = 4
                                    · subst hg4
                                      rw [run_cons_some nxt_4_div_four] at hrun
                                      exfalso
                                      exact incompatible_D2_D4 (E := add :: add :: add :: div 2 :: add :: add :: div 4 :: rest6) (i := 3) (j := 6) (by simp) (by simp) (by decide) hC
                                    · rw [run_cons_none (nxt_4_div g hg2 hg4)] at hrun
                                      simp at hrun
                  · by_cases hg4 : g = 4
                    · subst hg4
                      rw [run_cons_some nxt_4_div_four] at hrun
                      have h := rest_eq_nil (E := add :: add :: add :: div 4 :: rest3) hno1 (P := [add, add, add, div 4]) (R := rest3) rfl (by decide) (by decide)
                      subst h
                      exact Or.inr (Or.inr (Or.inl rfl))
                    · rw [run_cons_none (nxt_4_div g hg2 hg4)] at hrun
                      simp at hrun

/-! ## The excess fixed points of the five excursions -/

set_option maxHeartbeats 1000000 in
/-- Run the `R`-free excess recursion from `e`, returning the final excess and
the product of the divisors. -/
def exRun (e : ℚ) (a : ℕ) : List Step → ℚ × ℚ
  | [] => (e, 1)
  | add :: rest => exRun (e - 1 - a) (a + 1) rest
  | div g :: rest =>
      let r := exRun ((e - a) / g) (a / g) rest
      (r.1, r.2 * g)

set_option maxHeartbeats 1000000 in
/-- `K` such that the excursion's excess map is `e ↦ (e - K)/M`. -/
def exK (E : List Step) : ℚ := -((exRun 0 1 E).2) * (exRun 0 1 E).1

set_option maxHeartbeats 1000000 in
/-- `M`, the product of the divisors of the excursion. -/
def exM (E : List Step) : ℚ := (exRun 0 1 E).2

set_option maxHeartbeats 1000000 in
/-- The fixed point of the excess map. -/
def fixedPoint (E : List Step) : ℚ := - exK E / (exM E - 1)

set_option maxHeartbeats 1000000 in
theorem fixed_points :
    fixedPoint S1 = -4 ∧
    fixedPoint S2 = -4 ∧
    fixedPoint S3 = -13/3 ∧
    fixedPoint S6 = -5 ∧
    fixedPoint S5 = -47/9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [fixedPoint, exK, exM, exRun, S1, S2, S3, S6, S5]

/-! ## The root-offset lemma (L1) at the excursion level -/

set_option maxHeartbeats 1000000 in
/-- Offsets `delta` of class 0 in the excursion: every divide `(g,r)` forces
`delta = r+2 (mod g)`. -/
def admissibleOffsets (E : List Step) : List ℕ :=
  (List.range E.length).filter fun d => ∀ q ∈ divides E, (q.2 + 2) % q.1 = d % q.1

set_option maxHeartbeats 1000000 in
theorem offsets_S1 : admissibleOffsets S1 = [1] := by decide
set_option maxHeartbeats 1000000 in
theorem offsets_S2 : admissibleOffsets S2 = [1] := by decide
set_option maxHeartbeats 1000000 in
theorem offsets_S3 : admissibleOffsets S3 = [1] := by decide
set_option maxHeartbeats 1000000 in
theorem offsets_S6 : admissibleOffsets S6 = [1] := by decide
set_option maxHeartbeats 1000000 in
/-- An `S5` excursion can never contain class 0. -/
theorem offsets_S5 : admissibleOffsets S5 = [] := by decide

set_option maxHeartbeats 1000000 in
/-- For every compatible excursion, the only possible offset of class 0 is
`1`: this is L1 in the form used in section 38. -/
theorem excursion_offset_one (E : List Step) (hE : IsExcursion E) (hC : Compatible E) :
    ∀ d ∈ admissibleOffsets E, d = 1 := by
  intro d hd
  have hmem : d ∈ admissibleOffsets E := hd
  rcases excursion_classification E hE hC with h | h | h | h | h
  · subst h; simpa [offsets_S1] using hmem
  · subst h; simpa [offsets_S2] using hmem
  · subst h; simpa [offsets_S3] using hmem
  · subst h; simpa [offsets_S6] using hmem
  · subst h; simpa [offsets_S5] using hmem

/-! ## Affine excess maps and the convex-combination bound -/

/-- An affine excess map `e ↦ (e - K)/M` with `M > 1`. -/
structure Aff where
  K : ℚ
  M : ℚ
  hM : 1 < M

set_option maxHeartbeats 1000000 in
/-- The fixed point of an affine map. -/
def Aff.fp (f : Aff) : ℚ := -f.K / (f.M - 1)

set_option maxHeartbeats 1000000 in
/-- Composition: apply `f` first, then `g`. -/
def Aff.comp (f g : Aff) : Aff where
  K := f.K + f.M * g.K
  M := f.M * g.M
  hM := by nlinarith [f.hM, g.hM]

set_option maxHeartbeats 1000000 in
theorem Aff.comp_K (f g : Aff) : (f.comp g).K = f.K + f.M * g.K := rfl
set_option maxHeartbeats 1000000 in
theorem Aff.comp_M (f g : Aff) : (f.comp g).M = f.M * g.M := rfl

set_option maxHeartbeats 1000000 in
/-- The denominator of the composition is positive. -/
theorem Aff.comp_den_pos (f g : Aff) : 0 < f.M * g.M - 1 := by
  have h1 := f.hM; have h2 := g.hM; nlinarith

set_option maxHeartbeats 1000000 in
/-- **Convex-combination formula.** The fixed point of a composition is a
convex combination of the two fixed points. -/
theorem Aff.fp_comp (f g : Aff) :
    (f.comp g).fp =
      (f.M - 1) / (f.M * g.M - 1) * f.fp +
      f.M * (g.M - 1) / (f.M * g.M - 1) * g.fp := by
  unfold Aff.fp
  rw [Aff.comp_K, Aff.comp_M]
  have hd : f.M * g.M - 1 ≠ 0 := ne_of_gt (Aff.comp_den_pos f g)
  have h1 : f.M - 1 ≠ 0 := ne_of_gt (by linarith [f.hM])
  have h2 : g.M - 1 ≠ 0 := ne_of_gt (by linarith [g.hM])
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- The two weights are nonnegative and sum to one. -/
theorem Aff.weights (f g : Aff) :
    0 ≤ (f.M - 1) / (f.M * g.M - 1) ∧
    0 ≤ f.M * (g.M - 1) / (f.M * g.M - 1) ∧
    (f.M - 1) / (f.M * g.M - 1) + f.M * (g.M - 1) / (f.M * g.M - 1) = 1 := by
  have hd : 0 < f.M * g.M - 1 := Aff.comp_den_pos f g
  have hf : 0 < f.M - 1 := by linarith [f.hM]
  have hg : 0 < g.M - 1 := by linarith [g.hM]
  have hfm : 0 ≤ f.M := by linarith [f.hM]
  refine ⟨div_nonneg hf.le hd.le, div_nonneg (mul_nonneg hfm hg.le) hd.le, ?_⟩
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- A composition of maps whose fixed points are all `≥ c` has fixed point
`≥ c`. -/
theorem Aff.fp_comp_ge (l : List Aff) (c : ℚ) (h : ∀ f ∈ l, c ≤ f.fp) :
    ∀ (base : Aff), c ≤ base.fp → c ≤ (l.foldl Aff.comp base).fp := by
  induction l with
  | nil => intro base hb; exact hb
  | cons f rest ih =>
      intro base hb
      have hf : c ≤ f.fp := h f (by simp)
      have hrest : ∀ g ∈ rest, c ≤ g.fp := by
        intro g hg; exact h g (by simp [hg])
      have hbase : c ≤ (Aff.comp base f).fp := by
        obtain ⟨h1, h2, hsum⟩ := Aff.weights base f
        have e1 : 0 ≤ base.fp - c := by linarith
        have e2 : 0 ≤ f.fp - c := by linarith
        have hdiff : (Aff.comp base f).fp - c
            = ((base.M - 1) / (base.M * f.M - 1)) * (base.fp - c)
              + (base.M * (f.M - 1) / (base.M * f.M - 1)) * (f.fp - c) := by
          rw [Aff.fp_comp]
          linear_combination c * hsum
        have hpos : 0 ≤ ((base.M - 1) / (base.M * f.M - 1)) * (base.fp - c)
              + (base.M * (f.M - 1) / (base.M * f.M - 1)) * (f.fp - c) := by
          have p1 := mul_nonneg h1 e1
          have p2 := mul_nonneg h2 e2
          linarith
        linarith [hdiff, hpos]
      have := ih hrest (Aff.comp base f) hbase
      simpa [List.foldl_cons] using this

/-! ## The seed arithmetic -/

set_option maxHeartbeats 1000000 in
/-- With `eps_0 in [-7,-6)` and `R = d - 4 - eps_0`, `R >= 4` integral forces
`R = 5` and `eps_0 = -7`: the six-cycle. -/
theorem seed_arithmetic (eps0 : ℚ) (R : ℤ) (d : ℤ) (hd : d = 0 ∨ d = 2)
    (h4 : (4 : ℤ) ≤ R) (hR : (R : ℚ) = d - 4 - eps0)
    (hlo : -7 ≤ eps0) (hhi : eps0 < -6) :
    R = 5 ∧ eps0 = -7 := by
  rcases hd with rfl | rfl
  · -- d = 0 : R = -4 - eps0 <= 3
    norm_num at hR
    have hle : (R : ℚ) ≤ 3 := by linarith
    have : R ≤ 3 := by exact_mod_cast hle
    omega
  · -- d = 2 : 4 < R <= 5
    norm_num at hR
    have hle : (R : ℚ) ≤ 5 := by linarith
    have hgt : (4 : ℚ) < (R : ℚ) := by linarith
    have h1 : R ≤ 5 := by exact_mod_cast hle
    have h2 : 4 < R := by exact_mod_cast hgt
    have hR5 : R = 5 := by omega
    refine ⟨hR5, ?_⟩
    rw [hR5] at hR
    push_cast at hR
    linarith

set_option maxHeartbeats 1000000 in
/-- For `M = 5` the bound `eps_0 >= -65/9` together with `eps_0 != -7`
(the equality case is the six-cycle, which has no `alpha = 5` class) rules out
the integral case. -/
theorem seed_arithmetic_M5 (eps0 : ℚ) (R : ℤ) (d : ℤ) (hd : d = 0 ∨ d = 2)
    (h4 : (4 : ℤ) ≤ R) (hR : (R : ℚ) = d - 4 - eps0)
    (hlo : -(65/9) ≤ eps0) (hhi : eps0 < -6) (hne : eps0 ≠ -7) : False := by
  rcases hd with rfl | rfl
  · norm_num at hR
    have hlt : (R : ℚ) < 4 := by linarith
    have : R < 4 := by exact_mod_cast hlt
    omega
  · norm_num at hR
    have hlt : (R : ℚ) < 6 := by linarith
    have hgt : (4 : ℚ) < (R : ℚ) := by linarith
    have h1 : R < 6 := by exact_mod_cast hlt
    have h2 : 4 < R := by exact_mod_cast hgt
    have hR5 : R = 5 := by omega
    rw [hR5] at hR
    push_cast at hR
    exact hne (by linarith)

/-! ## Bridging the word to step lists -/

set_option maxHeartbeats 1000000 in
/-- The step type of class `r`: `add` when `g r = 1`, else the division by
`g r`. -/
def stepOf (g : ℕ → ℕ) (r : ℕ) : Step :=
  if g r = 1 then Step.add else Step.div (g r)

set_option maxHeartbeats 1000000 in
/-- The step list of the classes `r, r+1, ..., r+n-1`. -/
def stepsFrom (g : ℕ → ℕ) (r : ℕ) : ℕ → List Step
  | 0 => []
  | n + 1 => stepOf g r :: stepsFrom g (r + 1) n

set_option maxHeartbeats 1000000 in
/-- One step of the word corresponds to one step of `nxt` (for `M <= 5`). -/
theorem nxt_stepOf {a g : ℕ → ℕ} {r : ℕ} (h6 : a (r + 1) ≤ 5)
    (hstep : (g r = 1 ∧ a (r + 1) = a r + 1) ∨
             (1 < g r ∧ a r = a (r + 1) * g r)) :
    nxt (a r) (stepOf g r) = some (a (r + 1)) := by
  rcases hstep with ⟨hg, ha⟩ | ⟨hg, ha⟩
  · -- addition: a (r+1) = a r + 1 <= 5
    have hle : a r + 1 ≤ 5 := by omega
    have hg1 : g r = 1 := hg
    simp [stepOf, hg1, nxt, ha, hle]
  · -- division
    have hg1 : g r ≠ 1 := by omega
    have hdvd : g r ∣ a r := ⟨a (r + 1), by rw [ha, Nat.mul_comm]⟩
    have hdiv : a r / g r = a (r + 1) := by
      rw [ha]
      exact Nat.mul_div_cancel _ (by omega)
    simp [stepOf, hg1, nxt, hg, hdvd, hdiv]

set_option maxHeartbeats 1000000 in
/-- Running the word's first `n` steps from class `r` lands on `a (r+n)`
(for `M <= 5`). -/
theorem run_stepsFrom {a g : ℕ → ℕ} {r n : ℕ}
    (h6 : ∀ i, i < n → a (r + i + 1) ≤ 5)
    (hstep : ∀ i, i < n →
      (g (r + i) = 1 ∧ a (r + i + 1) = a (r + i) + 1) ∨
      (1 < g (r + i) ∧ a (r + i) = a (r + i + 1) * g (r + i))) :
    run (a r) (stepsFrom g r n) = some (a (r + n)) := by
  induction n generalizing r with
  | zero => simp [stepsFrom]
  | succ n ih =>
      show run (a r) (stepOf g r :: stepsFrom g (r + 1) n) = some (a (r + (n + 1)))
      rw [run_cons, nxt_stepOf (h6 0 (by omega)) (hstep 0 (by omega))]
      have h6' : ∀ i, i < n → a (r + 1 + i + 1) ≤ 5 := by
        intro i hi
        have := h6 (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hstep' : ∀ i, i < n →
          (g (r + 1 + i) = 1 ∧ a (r + 1 + i + 1) = a (r + 1 + i) + 1) ∨
          (1 < g (r + 1 + i) ∧ a (r + 1 + i) = a (r + 1 + i + 1) * g (r + 1 + i)) := by
        intro i hi
        have := hstep (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have h := ih (r := r + 1) h6' hstep'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-! ## The excess recursion along a step list -/

set_option maxHeartbeats 1000000 in
/-- The excess after running a step list from `e` at slope `a`. -/
def epsRun (e : ℤ) (a : ℕ) : List Step → ℤ
  | [] => e
  | add :: rest => epsRun (e - 1 - (a : ℤ)) (a + 1) rest
  | div g :: rest => epsRun ((e - (a : ℤ)) / (g : ℤ)) (a / g) rest

set_option maxHeartbeats 1000000 in
/-- The word's excess recursion, run along its first `n` steps. -/
theorem epsRun_stepsFrom {a g : ℕ → ℕ} {ε : ℕ → ℤ} {r n : ℕ}
    (hstep : ∀ i, i < n →
      (g (r + i) = 1 ∧ a (r + i + 1) = a (r + i) + 1) ∨
      (1 < g (r + i) ∧ a (r + i) = a (r + i + 1) * g (r + i)))
    (hε : ∀ i, i < n →
      (g (r + i) = 1 ∧ ε (r + i + 1) = ε (r + i) - 1 - (a (r + i) : ℤ)) ∨
      (1 < g (r + i) ∧ (g (r + i) : ℤ) * ε (r + i + 1) = ε (r + i) - (a (r + i) : ℤ))) :
    epsRun (ε r) (a r) (stepsFrom g r n) = ε (r + n) := by
  induction n generalizing r with
  | zero => simp [stepsFrom, epsRun]
  | succ n ih =>
      show epsRun (ε r) (a r) (stepOf g r :: stepsFrom g (r + 1) n) = ε (r + (n + 1))
      have hstep' : ∀ i, i < n →
          (g (r + 1 + i) = 1 ∧ a (r + 1 + i + 1) = a (r + 1 + i) + 1) ∨
          (1 < g (r + 1 + i) ∧ a (r + 1 + i) = a (r + 1 + i + 1) * g (r + 1 + i)) := by
        intro i hi
        have h := hstep (i + 1) (by omega)
        have e1 : r + 1 + i = r + (i + 1) := by omega
        rw [e1]
        exact h
      have hε' : ∀ i, i < n →
          (g (r + 1 + i) = 1 ∧ ε (r + 1 + i + 1) = ε (r + 1 + i) - 1 - (a (r + 1 + i) : ℤ)) ∨
          (1 < g (r + 1 + i) ∧ (g (r + 1 + i) : ℤ) * ε (r + 1 + i + 1) = ε (r + 1 + i) - (a (r + 1 + i) : ℤ)) := by
        intro i hi
        have h := hε (i + 1) (by omega)
        have e1 : r + 1 + i = r + (i + 1) := by omega
        rw [e1]
        exact h
      have hIH := ih (r := r + 1) hstep' hε'
      have hs := hstep 0 (by omega)
      simp only [Nat.add_zero] at hs
      have he0 := hε 0 (by omega)
      simp only [Nat.add_zero] at he0
      rcases hs with ⟨hg, ha⟩ | ⟨hg, ha⟩
      · -- addition
        rcases he0 with ⟨_, he⟩ | ⟨h1, _⟩
        · have hstep_of : stepOf g r = Step.add := by simp [stepOf, hg]
          rw [hstep_of]
          simp only [epsRun]
          rw [← he, ← ha]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hIH
        · omega
      · -- division
        rcases he0 with ⟨h1, _⟩ | ⟨_, he⟩
        · omega
        · have hg1 : g r ≠ 1 := by omega
          have hstep_of : stepOf g r = Step.div (g r) := by simp [stepOf, hg1]
          have ha' : a r / g r = a (r + 1) := by
            rw [ha]
            exact Nat.mul_div_cancel _ (by omega)
          have hgZ : (g r : ℤ) ≠ 0 := by omega
          have he' : (ε r - (a r : ℤ)) / (g r : ℤ) = ε (r + 1) := by
            rw [← he, Int.mul_comm]
            exact Int.mul_ediv_cancel _ hgZ
          rw [hstep_of]
          simp only [epsRun, ha', he']
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hIH

/-! ## Minimum principle over the cycle of excursions -/

set_option maxHeartbeats 1000000 in
/-- **Minimum principle.**  If a finite nonempty set of classes is permuted by
the "next excursion start" map and the excess changes along each excursion by
an affine map whose fixed point is `>= -5`, then the excess is `>= -5` at
every class of the set. -/
theorem min_excess_bound (S : Finset ℕ) (hS : S.Nonempty) (ε : ℕ → ℚ)
    (nxt : ℕ → ℕ) (K M : ℕ → ℚ)
    (hM : ∀ s ∈ S, 1 < M s)
    (hfp : ∀ s ∈ S, -5 ≤ -K s / (M s - 1))
    (hnxt : ∀ s ∈ S, nxt s ∈ S)
    (hinj : ∀ s ∈ S, ∀ t ∈ S, nxt s = nxt t → s = t)
    (hmap : ∀ s ∈ S, ε (nxt s) = (ε s - K s) / M s) :
    ∀ s ∈ S, -5 ≤ ε s := by
  classical
  -- `nxt` is a bijection of the finite set `S`
  have hsurj : ∀ s ∈ S, ∃ t ∈ S, nxt t = s := by
    intro s hs
    have himg : S.image nxt = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx
        exact hnxt y hyS
      · rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)]
    have : s ∈ S.image nxt := by rw [himg]; exact hs
    obtain ⟨t, htS, ht⟩ := Finset.mem_image.mp this
    exact ⟨t, htS, ht⟩
  -- the minimum `m` of the excess on `S`
  obtain ⟨s0, hs0S, hs0m⟩ := Finset.exists_mem_eq_inf' hS ε
  obtain ⟨s1, hs1S, hs1⟩ := hsurj s0 hs0S
  have hm_le : ε s1 ≥ S.inf' hS ε := Finset.inf'_le _ hs1S
  have hmap1 : ε s0 = (ε s1 - K s1) / M s1 := by
    rw [← hs1]; exact hmap s1 hs1S
  have hM1 : 1 < M s1 := hM s1 hs1S
  have hMs : 0 < M s1 := by linarith
  have hstep : (S.inf' hS ε - K s1) / M s1 ≤ ε s0 := by
    rw [hmap1]
    exact div_le_div_of_nonneg_right (by linarith) hMs.le
  have hmain : -K s1 / (M s1 - 1) ≤ S.inf' hS ε := by
    have h1 : S.inf' hS ε - K s1 ≤ S.inf' hS ε * M s1 := by
      have h := hstep
      rw [← hs0m] at h
      exact (div_le_iff₀ hMs).mp h
    rw [div_le_iff₀ (by linarith : (0:ℚ) < M s1 - 1)]
    nlinarith
  have hneg : -5 ≤ S.inf' hS ε := le_trans (hfp s1 hs1S) hmain
  intro s hs
  exact le_trans hneg (Finset.inf'_le _ hs)

/-! ## Words with `max alpha <= 5` always contain an `alpha = 1` class -/

set_option maxHeartbeats 1000000 in
/-- Under the absence of `alpha = 1`, no value can be `5`. -/
theorem no_five {a g : ℕ → ℕ}
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hpos : ∀ r, 1 ≤ a r) (ha5 : ∀ r, a r ≤ 5) (hno : ∀ r, a r ≠ 1) :
    ∀ r, a r ≠ 5 := by
  intro r h5
  have h1 : 2 ≤ a (r + 1) := by
    have := hpos (r + 1); have := hno (r + 1); omega
  rcases hstep r with ⟨hg, ha⟩ | ⟨hg, ha⟩
  · -- addition: `a (r+1) = 6`
    have := ha5 (r + 1); omega
  · -- division: `5 = a (r+1) * g r`
    have h2 : 2 ≤ g r := by omega
    have h3 : a (r + 1) * g r = 5 := by omega
    have hd : g r ∣ 5 := ⟨a (r + 1), by rw [← h5, ha, Nat.mul_comm]⟩
    have hg' : g r ≤ 5 := Nat.le_of_dvd (by norm_num) hd
    have ha' : a (r + 1) ≤ 5 := ha5 (r + 1)
    interval_cases a (r + 1) <;> interval_cases g r <;> omega

set_option maxHeartbeats 1000000 in
/-- The transition function of the `{2,3,4}` cycle. -/
def cyc (x : ℕ) : ℕ := if x = 2 then 3 else if x = 3 then 4 else if x = 4 then 2 else x

set_option maxHeartbeats 1000000 in
theorem cyc_two : cyc 2 = 3 := by simp [cyc]
set_option maxHeartbeats 1000000 in
theorem cyc_three : cyc 3 = 4 := by simp [cyc]
set_option maxHeartbeats 1000000 in
theorem cyc_four : cyc 4 = 2 := by simp [cyc]

set_option maxHeartbeats 1000000 in
theorem cyc_cyc_cyc {x : ℕ} (h : x = 2 ∨ x = 3 ∨ x = 4) : cyc (cyc (cyc x)) = x := by
  rcases h with rfl | rfl | rfl <;> simp [cyc]

set_option maxHeartbeats 1000000 in
/-- Under the absence of `alpha = 1` and `max alpha <= 5`, each step follows
the three-cycle `2 -> 3 -> 4 -> 2`. -/
theorem a_succ {a g : ℕ → ℕ}
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hpos : ∀ r, 1 ≤ a r) (ha5 : ∀ r, a r ≤ 5) (hno : ∀ r, a r ≠ 1)
    (hn5 : ∀ r, a r ≠ 5) (r : ℕ) : a (r + 1) = cyc (a r) := by
  have hr : a r = 2 ∨ a r = 3 ∨ a r = 4 := by
    have h1 := hpos r; have h2 := hno r; have h3 := hn5 r; have h4 := ha5 r; omega
  have h1 := hpos (r + 1)
  have h2 := hno (r + 1)
  have h3 := ha5 (r + 1)
  have h4n := hn5 (r + 1)
  rcases hstep r with ⟨hg, ha⟩ | ⟨hg, ha⟩
  · -- addition
    rcases hr with h | h | h
    · rw [h] at ha ⊢; rw [ha]; decide
    · rw [h] at ha ⊢; rw [ha]; decide
    · rw [h] at ha ⊢; omega
  · -- division
    have hg2 : 2 ≤ g r := by omega
    have ha2 : 2 ≤ a (r + 1) := by omega
    have h4 : 2 * 2 ≤ a (r + 1) * g r := Nat.mul_le_mul ha2 hg2
    rcases hr with h | h | h
    · rw [h] at ha; omega
    · rw [h] at ha; omega
    · -- `4 = a (r+1) * g r` with both factors `>= 2`
      rw [h] at ha ⊢
      have hdvd : a (r + 1) ∣ 4 := ⟨g r, ha⟩
      have hle : a (r + 1) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have haa : a (r + 1) = 2 := by
        interval_cases a (r + 1)
        · rfl
        · exact absurd hdvd (by norm_num)
        · exfalso; nlinarith [ha, hg2]
      rw [haa]
      simp [cyc]

set_option maxHeartbeats 1000000 in
/-- The values are `3`-periodic. -/
theorem period_three {a g : ℕ → ℕ}
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hpos : ∀ r, 1 ≤ a r) (ha5 : ∀ r, a r ≤ 5) (hno : ∀ r, a r ≠ 1)
    (hn5 : ∀ r, a r ≠ 5) (r : ℕ) : a (r + 3) = a r := by
  have h1 : a (r + 1) = cyc (a r) := a_succ hstep hpos ha5 hno hn5 r
  have h2 : a (r + 2) = cyc (a (r + 1)) := by
    have := a_succ hstep hpos ha5 hno hn5 (r + 1)
    simpa [Nat.add_assoc] using this
  have h3 : a (r + 3) = cyc (a (r + 2)) := by
    have := a_succ hstep hpos ha5 hno hn5 (r + 2)
    simpa [Nat.add_assoc] using this
  rw [h1] at h2
  rw [h2] at h3
  have hr : a r = 2 ∨ a r = 3 ∨ a r = 4 := by
    have h1 := hpos r; have h2 := hno r; have h3 := hn5 r; have h4 := ha5 r; omega
  rw [h3]
  exact cyc_cyc_cyc hr

set_option maxHeartbeats 1000000 in
/-- **`M <= 5` words contain an `alpha = 1` class.**  Otherwise the walk is a
power of the three-cycle `(2,3,4)`, and the division at the class with value
`4` (which occurs at two positions three apart) would need `2 | gcd(T, r+2)`
for two values of `r+2` of different parity. -/
theorem exists_alpha_one {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (hpos : ∀ r, 1 ≤ a r) (ha5 : ∀ r, a r ≤ 5) (hno : ∀ r, a r ≠ 1) : False := by
  have hn5 := no_five hstep hpos ha5 hno
  have hper3 := period_three hstep hpos ha5 hno hn5
  -- at a class with value `4` the step is the division `4 -> 2` with `g = 2`
  have step4 : ∀ r, a r = 4 → g r = 2 := by
    intro r hr
    have hs := a_succ hstep hpos ha5 hno hn5 r
    rw [hr] at hs
    have h2 : a (r + 1) = 2 := by simpa [cyc] using hs
    rcases hstep r with ⟨hg, ha⟩ | ⟨hg, ha⟩
    · rw [hr] at ha; omega
    · rw [hr] at ha
      rw [h2] at ha
      omega
  -- some class in `{0,1,2}` has value `4`
  have h0 : a 0 = 2 ∨ a 0 = 3 ∨ a 0 = 4 := by
    have h1 := hpos 0; have h2 := hno 0; have h3 := hn5 0; have h4 := ha5 0; omega
  have h4 : ∃ r0, r0 < 3 ∧ a r0 = 4 := by
    rcases h0 with h | h | h
    · refine ⟨2, by norm_num, ?_⟩
      have h1 : a 1 = cyc (a 0) := a_succ hstep hpos ha5 hno hn5 0
      rw [h] at h1
      have h1' : a 1 = 3 := by simpa [cyc] using h1
      have h2 : a 2 = cyc (a 1) := by
        have := a_succ hstep hpos ha5 hno hn5 1
        simpa [Nat.add_assoc] using this
      rw [h1'] at h2
      simpa [cyc] using h2
    · refine ⟨1, by norm_num, ?_⟩
      have h1 : a 1 = cyc (a 0) := a_succ hstep hpos ha5 hno hn5 0
      rw [h] at h1
      simpa [cyc] using h1
    · exact ⟨0, by norm_num, h⟩
  obtain ⟨r0, hr0, ha4⟩ := h4
  have hg2 : g r0 = 2 := step4 r0 ha4
  have hc := hclass r0
  rw [hg2] at hc
  have hdvd : 2 ∣ Nat.gcd T (r0 + 2) := by simpa using hc
  have h2dvd : 2 ∣ r0 + 2 := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
  -- the class `r0 + 3` also has value `4`
  have ha4' : a (r0 + 3) = 4 := by
    rw [hper3 r0]; exact ha4
  have hg2' : g (r0 + 3) = 2 := step4 (r0 + 3) ha4'
  have hc' := hclass (r0 + 3)
  rw [hg2'] at hc'
  have hdvd' : 2 ∣ Nat.gcd T (r0 + 3 + 2) := by simpa using hc'
  have h2dvd' : 2 ∣ r0 + 5 := by
    have := dvd_trans hdvd' (Nat.gcd_dvd_right _ _)
    simpa [Nat.add_assoc] using this
  omega

/-! ## The set of `alpha = 1` classes -/

set_option maxHeartbeats 1000000 in
/-- The `alpha = 1` classes of one period. -/
def ones (T : ℕ) (a : ℕ → ℕ) : Finset ℕ := (Finset.range T).filter (fun r => a r = 1)

set_option maxHeartbeats 1000000 in
/-- Periodicity iterated: `a (x + k*T) = a x`. -/
theorem a_add_mul {T : ℕ} {a : ℕ → ℕ} (ha_per : ∀ r, a (r + T) = a r) :
    ∀ (k x : ℕ), a (x + k * T) = a x := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
      intro x
      have h1 : x + (k + 1) * T = (x + k * T) + T := by ring
      rw [h1, ha_per, ih]

set_option maxHeartbeats 1000000 in
/-- Reducing a class modulo the period does not change its value. -/
theorem a_mod {T : ℕ} {a : ℕ → ℕ} (ha_per : ∀ r, a (r + T) = a r) (r : ℕ) :
    a (r % T) = a r := by
  have h := a_add_mul ha_per (r / T) (r % T)
  have hr : r % T + r / T * T = r := by
    rw [Nat.mul_comm]; exact Nat.mod_add_div r T
  rw [hr] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- A period contains an `alpha = 1` class. -/
theorem ones_nonempty {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (ha_per : ∀ r, a (r + T) = a r)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (hpos : ∀ r, 1 ≤ a r) (ha5 : ∀ r, a r ≤ 5) : (ones T a).Nonempty := by
  by_contra h
  have hno : ∀ r, a r ≠ 1 := by
    intro r hr
    apply h
    refine ⟨r % T, ?_⟩
    simp only [ones, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt r hT, by rw [a_mod ha_per]; exact hr⟩
  exact exists_alpha_one hT a g hstep hclass hpos ha5 hno

/-! ## The next `alpha = 1` class and the excursion step list -/

set_option maxHeartbeats 1000000 in
/-- From an `alpha = 1` class there is a later `alpha = 1` class. -/
theorem exists_next_one {T : ℕ} (hT : 0 < T) {a : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) :
    ∃ n, 0 < n ∧ a (s + n) = 1 := by
  refine ⟨T, hT, ?_⟩
  rw [ha_per]; exact hs

set_option maxHeartbeats 1000000 in
/-- The offset of the next `alpha = 1` class after `s`. -/
noncomputable def nextOffset {T : ℕ} (hT : 0 < T) {a : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) : ℕ :=
  Nat.find (exists_next_one hT ha_per s hs)

set_option maxHeartbeats 1000000 in
theorem nextOffset_pos {T : ℕ} (hT : 0 < T) {a : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) :
    0 < nextOffset hT ha_per s hs :=
  (Nat.find_spec (exists_next_one hT ha_per s hs)).1

set_option maxHeartbeats 1000000 in
theorem nextOffset_val {T : ℕ} (hT : 0 < T) {a : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) :
    a (s + nextOffset hT ha_per s hs) = 1 :=
  (Nat.find_spec (exists_next_one hT ha_per s hs)).2

set_option maxHeartbeats 1000000 in
theorem nextOffset_min {T : ℕ} (hT : 0 < T) {a : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1)
    {i : ℕ} (hi : 0 < i) (hlt : i < nextOffset hT ha_per s hs) :
    a (s + i) ≠ 1 := by
  intro h
  exact Nat.find_min (exists_next_one hT ha_per s hs) hlt ⟨hi, h⟩

set_option maxHeartbeats 1000000 in
/-- `divides` at an addition. -/
theorem divides_cons_add {rest : List Step} {s : Step} (hs : s = Step.add) :
    divides (s :: rest) = (divides rest).map (fun q => (q.1, q.2 + 1)) := by
  rw [hs]; rfl

set_option maxHeartbeats 1000000 in
/-- `divides` at a division. -/
theorem divides_cons_div {rest : List Step} {s : Step} {gg : ℕ} (hs : s = Step.div gg) :
    divides (s :: rest) = (gg, 0) :: (divides rest).map (fun q => (q.1, q.2 + 1)) := by
  rw [hs]; rfl

set_option maxHeartbeats 1000000 in
/-- Every divide of `stepsFrom g s n` comes from a class `s+i` with
`g (s+i) ≠ 1` and offset `i`. -/
theorem mem_divides_stepsFrom {g : ℕ → ℕ} :
    ∀ {n s : ℕ} {q : ℕ × ℕ}, q ∈ divides (stepsFrom g s n) →
      ∃ i, i < n ∧ q.1 = g (s + i) ∧ q.2 = i ∧ g (s + i) ≠ 1 := by
  intro n
  induction n with
  | zero =>
      intro s q h
      have h' : q ∈ ([] : List (ℕ × ℕ)) := h
      simp at h'
  | succ n ih =>
      intro s q h
      have hsteps : stepsFrom g s (n + 1) = stepOf g s :: stepsFrom g (s + 1) n := rfl
      rw [hsteps] at h
      by_cases hg1 : g s = 1
      · have hstep : stepOf g s = Step.add := by simp [stepOf, hg1]
        rw [divides_cons_add hstep] at h
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h
        obtain ⟨i, hi, h1, h2, h3⟩ := ih hq'
        refine ⟨i + 1, by omega, ?_, by simp [h2], ?_⟩
        · show q'.1 = g (s + (i + 1))
          rw [h1]; congr 1; omega
        · show g (s + (i + 1)) ≠ 1
          have e : s + (i + 1) = s + 1 + i := by omega
          rw [e]; exact h3
      · have hstep : stepOf g s = Step.div (g s) := by simp [stepOf, hg1]
        rw [divides_cons_div hstep] at h
        rcases List.mem_cons.mp h with h | h
        · rw [h]
          exact ⟨0, by omega, rfl, rfl, hg1⟩
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h
          obtain ⟨i, hi, h1, h2, h3⟩ := ih hq'
          refine ⟨i + 1, by omega, ?_, by simp [h2], ?_⟩
          · show q'.1 = g (s + (i + 1))
            rw [h1]; congr 1; omega
          · show g (s + (i + 1)) ≠ 1
            have e : s + (i + 1) = s + 1 + i := by omega
            rw [e]; exact h3

set_option maxHeartbeats 1000000 in
/-- Length of `stepsFrom`. -/
theorem stepsFrom_length (g : ℕ → ℕ) (s n : ℕ) : (stepsFrom g s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [stepsFrom, ih]

set_option maxHeartbeats 1000000 in
/-- The `i`-th step of `stepsFrom g s n`. -/
theorem stepsFrom_get {g : ℕ → ℕ} :
    ∀ {n s i : ℕ}, i < n → (stepsFrom g s n)[i]? = some (stepOf g (s + i)) := by
  intro n
  induction n with
  | zero => intro s i hi; omega
  | succ n ih =>
      intro s i hi
      rcases i with _ | i
      · rfl
      · have hi' : i < n := by omega
        have h := ih (s := s + 1) (i := i) hi'
        show (stepOf g s :: stepsFrom g (s + 1) n)[i + 1]? = some (stepOf g (s + (i + 1)))
        rw [List.getElem?_cons_succ, h, show s + 1 + i = s + (i + 1) by omega]

set_option maxHeartbeats 1000000 in
/-- The excursion step list is compatible when the word's classes satisfy the
congruences. -/
theorem compatibleAt_stepsFrom {T : ℕ} {g : ℕ → ℕ}
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2)) (s n : ℕ) :
    CompatibleAt s (stepsFrom g s n) := by
  intro q hq
  obtain ⟨i, hi, h1, h2, h3⟩ := mem_divides_stepsFrom hq
  rw [h1, h2]
  have hc := hclass (s + i)
  rcases hc with hc | hc
  · exact absurd hc h3
  · exact Nat.mod_eq_zero_of_dvd (dvd_trans hc (Nat.gcd_dvd_right _ _))

set_option maxHeartbeats 1000000 in
/-- The absence of four consecutive additions transfers from the word to the
step list. -/
theorem noFourAdds_stepsFrom {g : ℕ → ℕ}
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (s n : ℕ) : NoFourAdds (stepsFrom g s n) := by
  intro i hi hconj
  obtain ⟨h0, h1, h2, h3⟩ := hconj
  have hlen := stepsFrom_length g s n
  have e0 : stepOf g (s + i) = add := by
    have := stepsFrom_get (g := g) (n := n) (s := s) (i := i) (by omega)
    rw [this] at h0
    exact Option.some.inj h0
  have e1 : stepOf g (s + (i + 1)) = add := by
    have := stepsFrom_get (g := g) (n := n) (s := s) (i := i + 1) (by omega)
    rw [this] at h1
    exact Option.some.inj h1
  have e2 : stepOf g (s + (i + 2)) = add := by
    have := stepsFrom_get (g := g) (n := n) (s := s) (i := i + 2) (by omega)
    rw [this] at h2
    exact Option.some.inj h2
  have e3 : stepOf g (s + (i + 3)) = add := by
    have := stepsFrom_get (g := g) (n := n) (s := s) (i := i + 3) (by omega)
    rw [this] at h3
    exact Option.some.inj h3
  have g0 : g (s + i) = 1 := by
    by_contra h
    rw [stepOf, if_neg h] at e0
    simp at e0
  have g1 : g (s + (i + 1)) = 1 := by
    by_contra h
    rw [stepOf, if_neg h] at e1
    simp at e1
  have g2 : g (s + (i + 2)) = 1 := by
    by_contra h
    rw [stepOf, if_neg h] at e2
    simp at e2
  have g3 : g (s + (i + 3)) = 1 := by
    by_contra h
    rw [stepOf, if_neg h] at e3
    simp at e3
  exact h4 (s + i) ⟨g0, g1, g2, g3⟩

set_option maxHeartbeats 1000000 in
/-- Taking a prefix of `stepsFrom`. -/
theorem stepsFrom_take (g : ℕ → ℕ) :
    ∀ (i n s : ℕ), i ≤ n → (stepsFrom g s n).take i = stepsFrom g s i := by
  intro i
  induction i with
  | zero => intro n s _; rfl
  | succ i ih =>
      intro n s hi
      cases n with
      | zero => omega
      | succ n =>
          show (stepOf g s :: stepsFrom g (s + 1) n).take (i + 1) = stepsFrom g s (i + 1)
          rw [List.take_succ_cons]
          rw [ih n (s + 1) (by omega)]
          rfl

set_option maxHeartbeats 1000000 in
/-- The excursion step list of an `alpha = 1` class is an excursion (in the
`M <= 5` stratum). -/
theorem isExcursion_stepsFrom {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (ha5 : ∀ r, a r ≤ 5) (s : ℕ) (hs : a s = 1) :
    IsExcursion (stepsFrom g s (nextOffset hT ha_per s hs)) := by
  set n := nextOffset hT ha_per s hs with hn
  have hnpos : 0 < n := nextOffset_pos hT ha_per s hs
  have hlen : (stepsFrom g s n).length = n := stepsFrom_length g s n
  have hval : a (s + n) = 1 := nextOffset_val hT ha_per s hs
  have hstepn : ∀ i, i < n →
      (g (s + i) = 1 ∧ a (s + i + 1) = a (s + i) + 1) ∨
      (1 < g (s + i) ∧ a (s + i) = a (s + i + 1) * g (s + i)) := by
    intro i _
    have := hstep (s + i)
    simpa [Nat.add_assoc] using this
  have h6n : ∀ i, i < n → a (s + i + 1) ≤ 5 := by
    intro i _; exact ha5 (s + i + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- positive length
    rw [stepsFrom_length]
    exact hnpos
  · -- returns to `1`
    have h := run_stepsFrom (r := s) (n := n) h6n hstepn
    rw [hs, hval] at h
    exact h
  · -- no interior `1`
    intro i hi hlt
    have h := run_stepsFrom (r := s) (n := i) (fun j _ => ha5 (s + j + 1)) (fun j _ => by
      have := hstep (s + j); simpa [Nat.add_assoc] using this)
    have htake : (stepsFrom g s n).take i = stepsFrom g s i := stepsFrom_take g i n s (by omega)
    rw [hs] at h
    intro hcontra
    rw [htake, h] at hcontra
    exact nextOffset_min hT ha_per s hs hi (by omega) (Option.some.inj hcontra)
  · -- no four consecutive additions
    exact noFourAdds_stepsFrom h4 s n

/-! ## The affine form of the excess along a step list -/

set_option maxHeartbeats 1000000 in
/-- All divisors occurring in a step list are nonzero. -/
def NoZeroDiv : List Step → Prop
  | [] => True
  | Step.add :: rest => NoZeroDiv rest
  | Step.div g :: rest => g ≠ 0 ∧ NoZeroDiv rest

set_option maxHeartbeats 1000000 in
/-- The excess recursion over `ℚ`. -/
def epsRunQ (e : ℚ) (a : ℕ) : List Step → ℚ
  | [] => e
  | add :: rest => epsRunQ (e - 1 - (a : ℚ)) (a + 1) rest
  | div g :: rest => epsRunQ ((e - (a : ℚ)) / (g : ℚ)) (a / g) rest

set_option maxHeartbeats 1000000 in
/-- The accumulated constant `K` of the affine excess map. -/
def exKa (a : ℕ) : List Step → ℚ
  | [] => 0
  | add :: rest => (1 + (a : ℚ)) + exKa (a + 1) rest
  | div g :: rest => (a : ℚ) + (g : ℚ) * exKa (a / g) rest

set_option maxHeartbeats 1000000 in
/-- The product `M` of the divisors. -/
def exMa (a : ℕ) : List Step → ℚ
  | [] => 1
  | add :: rest => exMa (a + 1) rest
  | div g :: rest => (g : ℚ) * exMa (a / g) rest

set_option maxHeartbeats 1000000 in
theorem exMa_pos {a : ℕ} : ∀ {E : List Step}, NoZeroDiv E → 0 < exMa a E := by
  intro E
  induction E generalizing a with
  | nil => intro _; simp [exMa]
  | cons s rest ih =>
      intro h
      cases s with
      | add => simpa [exMa] using ih (a := a + 1) h
      | div g =>
          obtain ⟨hg, hrest⟩ := h
          have hg' : (0 : ℚ) < (g : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hg
          simpa [exMa] using mul_pos hg' (ih (a := a / g) hrest)

set_option maxHeartbeats 1000000 in
/-- **Affine form**: the excess map of a step list is `e ↦ (e - K)/M`. -/
theorem epsRunQ_affine (e : ℚ) (a : ℕ) {E : List Step} (h : NoZeroDiv E) :
    epsRunQ e a E = (e - exKa a E) / exMa a E := by
  induction E generalizing e a with
  | nil => simp [epsRunQ, exKa, exMa]
  | cons s rest ih =>
      cases s with
      | add =>
          have hrest : NoZeroDiv rest := h
          rw [epsRunQ, ih (e - 1 - (a:ℚ)) (a + 1) hrest, exKa, exMa]
          field_simp
          ring
      | div g =>
          obtain ⟨hg, hrest⟩ := h
          have hM : exMa (a / g) rest ≠ 0 := ne_of_gt (exMa_pos hrest)
          have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
          rw [epsRunQ, ih ((e - (a:ℚ)) / (g:ℚ)) (a / g) hrest, exKa, exMa]
          field_simp
          ring

set_option maxHeartbeats 1000000 in
/-- The fixed points of the five excursions, in the `exKa/exMa` form. -/
theorem fixed_points_affine :
    -exKa 1 S1 / (exMa 1 S1 - 1) = -4 ∧
    -exKa 1 S2 / (exMa 1 S2 - 1) = -4 ∧
    -exKa 1 S3 / (exMa 1 S3 - 1) = -13/3 ∧
    -exKa 1 S6 / (exMa 1 S6 - 1) = -5 ∧
    -exKa 1 S5 / (exMa 1 S5 - 1) = -47/9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [exKa, exMa, S1, S2, S3, S6, S5]

set_option maxHeartbeats 1000000 in
/-- The excess recursion over `ℚ`, run along the word's first `n` steps. -/
theorem epsRunQ_stepsFrom {a g : ℕ → ℕ} {ε : ℕ → ℚ} {r n : ℕ}
    (hstep : ∀ i, i < n →
      (g (r + i) = 1 ∧ a (r + i + 1) = a (r + i) + 1) ∨
      (1 < g (r + i) ∧ a (r + i) = a (r + i + 1) * g (r + i)))
    (hε : ∀ i, i < n →
      (g (r + i) = 1 ∧ ε (r + i + 1) = ε (r + i) - 1 - (a (r + i) : ℚ)) ∨
      (1 < g (r + i) ∧ ε (r + i + 1) = (ε (r + i) - (a (r + i) : ℚ)) / (g (r + i) : ℚ))) :
    epsRunQ (ε r) (a r) (stepsFrom g r n) = ε (r + n) := by
  induction n generalizing r with
  | zero => simp [stepsFrom, epsRunQ]
  | succ n ih =>
      show epsRunQ (ε r) (a r) (stepOf g r :: stepsFrom g (r + 1) n) = ε (r + (n + 1))
      have hstep' : ∀ i, i < n →
          (g (r + 1 + i) = 1 ∧ a (r + 1 + i + 1) = a (r + 1 + i) + 1) ∨
          (1 < g (r + 1 + i) ∧ a (r + 1 + i) = a (r + 1 + i + 1) * g (r + 1 + i)) := by
        intro i hi
        have h := hstep (i + 1) (by omega)
        have e1 : r + 1 + i = r + (i + 1) := by omega
        rw [e1]
        exact h
      have hε' : ∀ i, i < n →
          (g (r + 1 + i) = 1 ∧ ε (r + 1 + i + 1) = ε (r + 1 + i) - 1 - (a (r + 1 + i) : ℚ)) ∨
          (1 < g (r + 1 + i) ∧ ε (r + 1 + i + 1) = (ε (r + 1 + i) - (a (r + 1 + i) : ℚ)) / (g (r + 1 + i) : ℚ)) := by
        intro i hi
        have h := hε (i + 1) (by omega)
        have e1 : r + 1 + i = r + (i + 1) := by omega
        rw [e1]
        exact h
      have hIH := ih (r := r + 1) hstep' hε'
      have hs := hstep 0 (by omega)
      simp only [Nat.add_zero] at hs
      have he0 := hε 0 (by omega)
      simp only [Nat.add_zero] at he0
      rcases hs with ⟨hg, ha⟩ | ⟨hg, ha⟩
      · rcases he0 with ⟨_, he⟩ | ⟨h1, _⟩
        · have hstep_of : stepOf g r = Step.add := by simp [stepOf, hg]
          rw [hstep_of]
          simp only [epsRunQ]
          rw [← he, ← ha]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hIH
        · omega
      · rcases he0 with ⟨h1, _⟩ | ⟨_, he⟩
        · omega
        · have hg1 : g r ≠ 1 := by omega
          have hstep_of : stepOf g r = Step.div (g r) := by simp [stepOf, hg1]
          have ha' : a r / g r = a (r + 1) := by
            rw [ha]
            exact Nat.mul_div_cancel _ (by omega)
          have he' : (ε r - (a r : ℚ)) / (g r : ℚ) = ε (r + 1) := by
            rw [← he]
          rw [hstep_of]
          simp only [epsRunQ, ha', he']
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hIH

/-! ## L1: the root is at an `alpha = 1` class -/

set_option maxHeartbeats 1000000 in
/-- The excursion from any `alpha = 1` class is one of the five. -/
theorem excursion_classified {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (ha5 : ∀ r, a r ≤ 5) (s : ℕ) (hs : a s = 1) :
    (stepsFrom g s (nextOffset hT ha_per s hs) = S1 ∨
     stepsFrom g s (nextOffset hT ha_per s hs) = S2 ∨
     stepsFrom g s (nextOffset hT ha_per s hs) = S3 ∨
     stepsFrom g s (nextOffset hT ha_per s hs) = S6 ∨
     stepsFrom g s (nextOffset hT ha_per s hs) = S5) := by
  apply excursion_classification
  · exact isExcursion_stepsFrom hT ha_per hstep h4 ha5 s hs
  · exact ⟨s, compatibleAt_stepsFrom hclass s _⟩

set_option maxHeartbeats 1000000 in
/-- A divisor of a division at class `r` divides the period. -/
theorem div_dvd_period {T : ℕ} {g : ℕ → ℕ}
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2)) {r : ℕ} (h : g r ≠ 1) :
    g r ∣ T := by
  rcases hclass r with hc | hc
  · exact absurd hc h
  · exact dvd_trans hc (Nat.gcd_dvd_left _ _)

set_option maxHeartbeats 1000000 in
/-- Class `0` is not an `alpha = 1` class. -/
theorem alpha_zero_ne_one {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (ha5 : ∀ r, a r ≤ 5) (h0 : a 0 = 1) : False := by
  have hcls := excursion_classified hT ha_per hstep hclass h4 ha5 0 h0
  have hc := compatibleAt_stepsFrom (g := g) hclass 0 (nextOffset hT ha_per 0 h0)
  rcases hcls with h | h | h | h | h
  · rw [h] at hc
    have hq := hc (2, 1) (by decide)
    norm_num at hq
  · rw [h] at hc
    have hq := hc (3, 2) (by decide)
    norm_num at hq
  · rw [h] at hc
    have hq := hc (4, 3) (by decide)
    norm_num at hq
  · rw [h] at hc
    have hq := hc (2, 3) (by decide)
    norm_num at hq
  · rw [h] at hc
    have hq := hc (2, 3) (by decide)
    norm_num at hq

set_option maxHeartbeats 1000000 in
/-- The step at offset `r` of the excursion is a division by `gg`. -/
theorem step_at_div {g : ℕ → ℕ} {n sp r gg : ℕ} {E : List Step}
    (hE : stepsFrom g sp n = E) (hr : r < n) (hget : E[r]? = some (Step.div gg)) :
    g (sp + r) = gg := by
  have h := stepsFrom_get (g := g) (n := n) (s := sp) (i := r) hr
  rw [hE] at h
  rw [hget] at h
  have hstep : stepOf g (sp + r) = Step.div gg := (Option.some.inj h).symm
  unfold stepOf at hstep
  split at hstep
  · simp at hstep
  · rename_i hne
    simp at hstep
    omega

set_option maxHeartbeats 1000000 in
/-- **L1**: class `0` has value `2` and class `T-1` has value `1`. -/
theorem L1_root {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (hpos : ∀ r, 1 ≤ a r) (ha5 : ∀ r, a r ≤ 5) :
    a 0 = 2 ∧ a (T - 1) = 1 := by
  have hne1 : a 0 ≠ 1 := fun h => alpha_zero_ne_one hT ha_per hstep hclass h4 ha5 h
  have hS := ones_nonempty hT a g ha_per hstep hclass hpos ha5
  set S := ones T a with hSdef
  set sp := S.max' hS with hsp
  have hsp_mem : sp ∈ S := S.max'_mem hS
  have hsp_le : ∀ x ∈ S, x ≤ sp := fun x hx => Finset.le_max' S x hx
  have hsp_lt : sp < T := by
    have := Finset.mem_filter.mp hsp_mem
    simpa [hSdef, ones] using this.1
  have hsp_val : a sp = 1 := by
    have := Finset.mem_filter.mp hsp_mem
    simpa [hSdef, ones] using this.2
  have hsp_pos : 0 < sp := by
    rcases Nat.eq_zero_or_pos sp with h | h
    · rw [h] at hsp_val; exact absurd hsp_val hne1
    · exact h
  set n := nextOffset hT ha_per sp hsp_val with hn
  have hn_pos : 0 < n := nextOffset_pos hT ha_per sp hsp_val
  have hn_val : a (sp + n) = 1 := nextOffset_val hT ha_per sp hsp_val
  have hno_between : ∀ u, sp < u → u < T → a u ≠ 1 := by
    intro u h1 h2 h3
    have hu : u ∈ S := by
      simp only [hSdef, ones, Finset.mem_filter, Finset.mem_range]
      exact ⟨h2, h3⟩
    have := hsp_le u hu
    omega
  have hge : T ≤ sp + n := by
    by_contra hlt
    exact hno_between (sp + n) (by omega) (by omega) hn_val
  have hne : sp + n ≠ T := by
    intro h
    have hAT : a 0 = a T := by simpa using (ha_per 0).symm
    have h0 : a 0 = 1 := by
      rw [hAT, ← h]
      exact hn_val
    exact hne1 h0
  have hgt : T < sp + n := by omega
  set δ := T - sp with hδ
  have hδ_pos : 0 < δ := by omega
  have hδ_lt : δ < n := by omega
  have hδT : sp + δ = T := by omega
  have hcls := excursion_classified hT ha_per hstep hclass h4 ha5 sp hsp_val
  have hc := compatibleAt_stepsFrom (g := g) hclass sp n
  -- the offset is `1`
  have hδ1 : δ = 1 := by
    rcases hcls with h | h | h | h | h
    · -- S1
      rw [h] at hc
      have hn2 : n = 2 := by rw [← stepsFrom_length g sp n, h]; simp [S1]
      have hg2 : g (sp + 1) = 2 := step_at_div (n := n) (sp := sp) (r := 1) (gg := 2) h (by omega) (by decide)
      have hgr : g (sp + 1) ∣ T := div_dvd_period hclass (by rw [hg2]; omega)
      have hc1 : (sp + 1 + 2) % 2 = 0 := by have := hc (2, 1) (by decide); simpa using this
      rw [hg2] at hgr
      have h1 : (sp + δ) % 2 = 0 := by
        rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr
      omega
    · -- S2
      rw [h] at hc
      have hn2 : n = 3 := by rw [← stepsFrom_length g sp n, h]; simp [S2]
      have hg2 : g (sp + 2) = 3 := step_at_div (n := n) (sp := sp) (r := 2) (gg := 3) h (by omega) (by decide)
      have hgr : g (sp + 2) ∣ T := div_dvd_period hclass (by rw [hg2]; omega)
      have hc1 : (sp + 2 + 2) % 3 = 0 := by have := hc (3, 2) (by decide); simpa using this
      rw [hg2] at hgr
      have h1 : (sp + δ) % 3 = 0 := by
        rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr
      omega
    · -- S3
      rw [h] at hc
      have hn2 : n = 4 := by rw [← stepsFrom_length g sp n, h]; simp [S3]
      have hg2 : g (sp + 3) = 4 := step_at_div (n := n) (sp := sp) (r := 3) (gg := 4) h (by omega) (by decide)
      have hgr : g (sp + 3) ∣ T := div_dvd_period hclass (by rw [hg2]; omega)
      have hc1 : (sp + 3 + 2) % 4 = 0 := by have := hc (4, 3) (by decide); simpa using this
      rw [hg2] at hgr
      have h1 : (sp + δ) % 4 = 0 := by
        rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr
      omega
    · -- S6
      rw [h] at hc
      have hn2 : n = 6 := by rw [← stepsFrom_length g sp n, h]; simp [S6]
      have hg2 : g (sp + 3) = 2 := step_at_div (n := n) (sp := sp) (r := 3) (gg := 2) h (by omega) (by decide)
      have hg3 : g (sp + 5) = 3 := step_at_div (n := n) (sp := sp) (r := 5) (gg := 3) h (by omega) (by decide)
      have hgr : g (sp + 3) ∣ T := div_dvd_period hclass (by rw [hg2]; omega)
      have hgr3 : g (sp + 5) ∣ T := div_dvd_period hclass (by rw [hg3]; omega)
      have hc1 : (sp + 3 + 2) % 2 = 0 := by have := hc (2, 3) (by decide); simpa using this
      have hc2 : (sp + 5 + 2) % 3 = 0 := by have := hc (3, 5) (by decide); simpa using this
      rw [hg2] at hgr
      rw [hg3] at hgr3
      have h1 : (sp + δ) % 2 = 0 := by rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr
      have h2 : (sp + δ) % 3 = 0 := by rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr3
      omega
    · -- S5
      rw [h] at hc
      have hn2 : n = 8 := by rw [← stepsFrom_length g sp n, h]; simp [S5]
      have hg2 : g (sp + 3) = 2 := step_at_div (n := n) (sp := sp) (r := 3) (gg := 2) h (by omega) (by decide)
      have hg3 : g (sp + 7) = 5 := step_at_div (n := n) (sp := sp) (r := 7) (gg := 5) h (by omega) (by decide)
      have hgr : g (sp + 3) ∣ T := div_dvd_period hclass (by rw [hg2]; omega)
      have hgr3 : g (sp + 7) ∣ T := div_dvd_period hclass (by rw [hg3]; omega)
      have hc1 : (sp + 3 + 2) % 2 = 0 := by have := hc (2, 3) (by decide); simpa using this
      have hc2 : (sp + 7 + 2) % 5 = 0 := by have := hc (5, 7) (by decide); simpa using this
      rw [hg2] at hgr
      rw [hg3] at hgr3
      have h1 : (sp + δ) % 2 = 0 := by rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr
      have h2 : (sp + δ) % 5 = 0 := by rw [hδT]; exact Nat.mod_eq_zero_of_dvd hgr3
      omega
  have hsp1 : sp + 1 = T := by omega
  have hsp_eq : sp = T - 1 := by omega
  have hT1 : a (T - 1) = 1 := by rw [← hsp_eq]; exact hsp_val
  refine ⟨?_, hT1⟩
  -- the step at `T-1` is an addition into class `0`
  have hsT : a (sp + 1) = a 0 := by
    have h1 : sp + 1 = T := by omega
    rw [h1]
    simpa using (ha_per 0)
  rcases hstep sp with ⟨hg, ha⟩ | ⟨hg, ha⟩
  · rw [hsp_eq] at ha hsT
    omega
  · exfalso
    have h2 : a 0 * g sp = 1 := by
      rw [← hsT, ← ha, hsp_val]
    have h3 : a 0 ∣ 1 := by
      rw [← h2]
      exact Nat.dvd_mul_right (a 0) (g sp)
    exact hne1 (Nat.dvd_one.mp h3)





-- The general seed arithmetic: `alpha_0 = 2`, `v(0) = 2*R + 4 + eps_0 = c*R + d`,
-- `(c,d) in {1,2} x {0,2}`, `R >= 4`, `eps_0 in [-7,-6]` forces the excess at
-- the `alpha = 1` class `T-1` to vanish: `R + eps_0 + 2 = 0`.
set_option maxHeartbeats 1000000 in
theorem seed_final (ε₀ : ℚ) (R c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R) (hlo : -7 ≤ ε₀) (hhi : ε₀ ≤ -6)
    (hseed : (R : ℚ) * 2 + 4 + ε₀ = (c : ℚ) * (R : ℚ) + (d : ℚ)) :
    (R : ℚ) + ε₀ + 2 = 0 := by
  rcases hc with rfl | rfl
  · -- c = 1
    rcases hd with rfl | rfl
    · -- d = 0 : R = -4 - eps0 <= 3
      have hRq : (R : ℚ) = -4 - ε₀ := by
        set h := hseed
        norm_num at h
        linarith
      have hle : (R : ℚ) ≤ 3 := by linarith
      have : R ≤ 3 := by exact_mod_cast hle
      omega
    · -- d = 2 : R = -2 - eps0
      have hRq : (R : ℚ) = -2 - ε₀ := by
        set h := hseed
        norm_num at h
        linarith
      linarith
  · -- c = 2 : eps0 = d - 4 in {-4, -2}, contradicts eps0 <= -6
    have hε : ε₀ = (d : ℚ) - 4 := by
      rcases hd with rfl | rfl
      · set h := hseed; norm_num at h; linarith
      · set h := hseed; norm_num at h; linarith
    rcases hd with rfl | rfl
    · norm_num at hε
      linarith
    · norm_num at hε
      linarith

-- The `M = 5` variant: `eps_0 in [-(65/9), -6]` still forces the excess at
-- the `alpha = 1` class to vanish.
set_option maxHeartbeats 1000000 in
theorem seed_final_le (ε₀ : ℚ) (R c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R) (hlo : -(65/9 : ℚ) ≤ ε₀) (hhi : ε₀ ≤ -6)
    (hseed : (R : ℚ) * 2 + 4 + ε₀ = (c : ℚ) * (R : ℚ) + (d : ℚ)) :
    (R : ℚ) + ε₀ + 2 = 0 := by
  rcases hc with rfl | rfl
  · rcases hd with rfl | rfl
    · have hRq : (R : ℚ) = -4 - ε₀ := by
        set h := hseed
        norm_num at h
        linarith
      have : R < 4 := by
        have : (R : ℚ) < 4 := by linarith
        exact_mod_cast this
      omega
    · have hRq : (R : ℚ) = -2 - ε₀ := by
        set h := hseed
        norm_num at h
        linarith
      linarith
  · have hε : ε₀ = (d : ℚ) - 4 := by
      rcases hd with rfl | rfl
      · set h := hseed; norm_num at h; linarith
      · set h := hseed; norm_num at h; linarith
    rcases hd with rfl | rfl
    · norm_num at hε
      linarith
    · norm_num at hε
      linarith

/-! ## Affine fold bounds -/

set_option maxHeartbeats 1000000 in
/-- Composition preserves an upper bound on the fixed point. -/
theorem Aff.fp_comp_le (f g : Aff) {c : ℚ} (hf : f.fp ≤ c) (hg : g.fp ≤ c) :
    (Aff.comp f g).fp ≤ c := by
  obtain ⟨h1, h2, hsum⟩ := Aff.weights f g
  have e1 : f.fp - c ≤ 0 := by linarith
  have e2 : g.fp - c ≤ 0 := by linarith
  have hdiff : (Aff.comp f g).fp - c
      = ((f.M - 1) / (f.M * g.M - 1)) * (f.fp - c)
        + (f.M * (g.M - 1) / (f.M * g.M - 1)) * (g.fp - c) := by
    rw [Aff.fp_comp]
    linear_combination c * hsum
  have hw1 : 0 ≤ (f.M - 1) / (f.M * g.M - 1) :=
    div_nonneg (by linarith [f.hM]) (Aff.comp_den_pos f g).le
  have hw2 : 0 ≤ f.M * (g.M - 1) / (f.M * g.M - 1) :=
    div_nonneg (mul_nonneg (by linarith [f.hM]) (by linarith [g.hM]))
      (Aff.comp_den_pos f g).le
  have hnonpos : ((f.M - 1) / (f.M * g.M - 1)) * (f.fp - c)
      + (f.M * (g.M - 1) / (f.M * g.M - 1)) * (g.fp - c) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw1 e1)
      (mul_nonpos_of_nonneg_of_nonpos hw2 e2)
  linarith

set_option maxHeartbeats 1000000 in
/-- A fold of maps whose fixed points are all `≤ c` has fixed point `≤ c`. -/
theorem Aff.fold_fp_le (l : List Aff) (c : ℚ) (h : ∀ f ∈ l, f.fp ≤ c) :
    ∀ (base : Aff), base.fp ≤ c → (l.foldl Aff.comp base).fp ≤ c := by
  induction l with
  | nil => intro base hb; exact hb
  | cons f rest ih =>
      intro base hb
      have hf : f.fp ≤ c := h f (by simp)
      have hrest : ∀ g ∈ rest, g.fp ≤ c := by
        intro g hg; exact h g (by simp [hg])
      have hbase : (Aff.comp base f).fp ≤ c := Aff.fp_comp_le base f hb hf
      have := ih hrest (Aff.comp base f) hbase
      simpa [List.foldl_cons] using this

set_option maxHeartbeats 1000000 in
/-- A fold of maps whose fixed points are all `≥ c` has fixed point `≥ c`. -/
theorem Aff.fold_fp_ge (l : List Aff) (c : ℚ) (h : ∀ f ∈ l, c ≤ f.fp) :
    ∀ (base : Aff), c ≤ base.fp → c ≤ (l.foldl Aff.comp base).fp := by
  induction l with
  | nil => intro base hb; exact hb
  | cons f rest ih =>
      intro base hb
      have hf : c ≤ f.fp := h f (by simp)
      have hrest : ∀ g ∈ rest, c ≤ g.fp := by
        intro g hg; exact h g (by simp [hg])
      have hbase : c ≤ (Aff.comp base f).fp := by
        have := Aff.fp_comp_ge [f] c (by
          intro g hg
          rw [List.mem_singleton] at hg
          subst g
          exact hf) base hb
        simpa [List.foldl] using this
      have := ih hrest (Aff.comp base f) hbase
      simpa [List.foldl_cons] using this

/-! ## Appending step lists: slope, excess, K, M -/

set_option maxHeartbeats 1000000 in
/-- The slope value carried along a step list by the excess recursion. -/
def epsSlope (a : ℕ) : List Step → ℕ
  | [] => a
  | add :: rest => epsSlope (a + 1) rest
  | div g :: rest => epsSlope (a / g) rest

set_option maxHeartbeats 1000000 in
theorem epsSlope_run {a b : ℕ} : ∀ {E : List Step}, run a E = some b →
    epsSlope a E = b := by
  intro E
  induction E generalizing a b with
  | nil => intro h; exact Option.some.inj (by simpa [run, epsSlope] using h)
  | cons s rest ih =>
      intro h
      cases s with
      | add =>
          have h' : run (a + 1) rest = some b := by
            have hh := h
            rw [run_cons] at hh
            unfold nxt at hh
            by_cases hle : a + 1 ≤ 5
            · simp only [hle, Option.bind_some] at hh
              exact hh
            · simp only [hle, Option.bind_none] at hh
              cases hh
          have := ih (a := a + 1) (b := b) h'
          simpa [epsSlope] using this
      | div g =>
          have h' : run (a / g) rest = some b := by
            have hh := h
            rw [run_cons] at hh
            unfold nxt at hh
            by_cases hle : 1 < g ∧ g ∣ a
            · simp only [hle, Option.bind_some] at hh
              exact hh
            · simp only [hle, Option.bind_none] at hh
              cases hh
          have := ih (a := a / g) (b := b) h'
          simpa [epsSlope] using this

set_option maxHeartbeats 1000000 in
theorem epsRunQ_append (e : ℚ) (a : ℕ) : ∀ (E F : List Step),
    epsRunQ e a (E ++ F) = epsRunQ (epsRunQ e a E) (epsSlope a E) F := by
  intro E
  induction E generalizing e a with
  | nil => intro F; simp [epsRunQ, epsSlope]
  | cons s rest ih =>
      intro F
      cases s with
      | add => simp [epsRunQ, epsSlope, ih]
      | div g => simp [epsRunQ, epsSlope, ih]

set_option maxHeartbeats 1000000 in
theorem exKa_append (a : ℕ) : ∀ (E F : List Step),
    exKa a (E ++ F) = exKa a E + exMa a E * exKa (epsSlope a E) F := by
  intro E
  induction E generalizing a with
  | nil => intro F; simp [exKa, exMa, epsSlope]
  | cons s rest ih =>
      intro F
      cases s with
      | add =>
          change (1 + (a : ℚ)) + exKa (a + 1) (rest ++ F)
            = exKa a (add :: rest) + exMa a (add :: rest) * exKa (epsSlope a (add :: rest)) F
          rw [ih]
          simp only [exKa, exMa, epsSlope]
          ring
      | div g =>
          change (a : ℚ) + (g : ℚ) * exKa (a / g) (rest ++ F)
            = exKa a (div g :: rest) + exMa a (div g :: rest) * exKa (epsSlope a (div g :: rest)) F
          rw [ih]
          simp only [exKa, exMa, epsSlope]
          ring

set_option maxHeartbeats 1000000 in
theorem exMa_append (a : ℕ) : ∀ (E F : List Step),
    exMa a (E ++ F) = exMa a E * exMa (epsSlope a E) F := by
  intro E
  induction E generalizing a with
  | nil => intro F; simp [exMa, epsSlope]
  | cons s rest ih =>
      intro F
      cases s with
      | add =>
          change exMa (a + 1) (rest ++ F)
            = exMa a (add :: rest) * exMa (epsSlope a (add :: rest)) F
          rw [ih]
          simp only [exMa, epsSlope]
      | div g =>
          change (g : ℚ) * exMa (a / g) (rest ++ F)
            = exMa a (div g :: rest) * exMa (epsSlope a (div g :: rest)) F
          rw [ih]
          simp only [exMa, epsSlope]
          ring

set_option maxHeartbeats 1000000 in
theorem run_append {a : ℕ} : ∀ (E F : List Step), run a (E ++ F) =
    (run a E).bind fun b => run b F := by
  intro E
  induction E generalizing a with
  | nil => intro F; rfl
  | cons s rest ih =>
      intro F
      change run a (s :: (rest ++ F)) = (run a (s :: rest)).bind (fun b => run b F)
      rw [run_cons]
      rw [run_cons]
      rw [Option.bind_assoc]
      congr 1
      funext b
      exact ih (a := b) F

/-! ## The divisors of the word's step lists are nonzero and at least 2 -/

set_option maxHeartbeats 1000000 in
theorem g_ne_zero_of_class {T : ℕ} {g : ℕ → ℕ}
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2)) (r : ℕ) : g r ≠ 0 := by
  rcases hclass r with h | h
  · rw [h]; norm_num
  · intro hz
    rw [hz] at h
    have hpos := Nat.gcd_pos_of_pos_right T (by omega : 0 < r + 2)
    exact (ne_of_gt hpos) (Nat.eq_zero_of_zero_dvd h)

set_option maxHeartbeats 1000000 in
theorem noZeroDiv_stepsFrom {g : ℕ → ℕ} (hg : ∀ r, g r ≠ 0) :
    ∀ (s n : ℕ), NoZeroDiv (stepsFrom g s n) := by
  intro s n
  induction n generalizing s with
  | zero => simp [stepsFrom, NoZeroDiv]
  | succ n ih =>
      by_cases h1 : g s = 1
      · rw [stepsFrom, stepOf]
        rw [if_pos h1]
        exact ih (s + 1)
      · rw [stepsFrom, stepOf]
        rw [if_neg h1]
        exact ⟨hg s, ih (s + 1)⟩

set_option maxHeartbeats 1000000 in
/-- Every divisor in the word's step list is at least 2. -/
theorem divs_ge_two_stepsFrom {a g : ℕ → ℕ}
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r)) :
    ∀ (s n : ℕ), ∀ (i : ℕ), i < n → ∀ (gg : ℕ),
      (stepsFrom g s n)[i]? = some (Step.div gg) → 2 ≤ gg := by
  intro s n i hi gg h
  have hget := stepsFrom_get (g := g) (n := n) (s := s) (i := i) hi
  rw [hget] at h
  have hs : stepOf g (s + i) = Step.div gg := Option.some.inj h
  unfold stepOf at hs
  split at hs
  · simp at hs
  · rename_i hne
    simp at hs
    subst gg
    rcases hstep (s + i) with ⟨hg1, _⟩ | ⟨hg, _⟩
    · exact absurd hg1 hne
    · omega

set_option maxHeartbeats 1000000 in
/-- The product of the divisors is at least 1 when every divisor is at least 2. -/
theorem exMa_ge_one {a : ℕ} : ∀ {E : List Step},
    (∀ (i : ℕ), i < E.length → ∀ (g : ℕ),
      E[i]? = some (Step.div g) → 2 ≤ g) → 1 ≤ exMa a E := by
  intro E
  induction E generalizing a with
  | nil => intro _; simp [exMa]
  | cons s rest ih =>
      intro h
      cases s with
      | add =>
          have h' : ∀ (i : ℕ), i < rest.length → ∀ (g : ℕ),
              rest[i]? = some (Step.div g) → 2 ≤ g := by
            intro i hi g hg
            exact h (i + 1) (by rw [List.length_cons]; omega) g (by
              simpa using hg)
          simpa [exMa] using ih h'
      | div g =>
          have hg2 : 2 ≤ g := h 0 (by rw [List.length_cons]; omega) g (by simp)
          have h' : ∀ (i : ℕ), i < rest.length → ∀ (gg : ℕ),
              rest[i]? = some (Step.div gg) → 2 ≤ gg := by
            intro i hi gg hgg
            exact h (i + 1) (by rw [List.length_cons]; omega) gg (by
              simpa using hgg)
          have hrest : 1 ≤ exMa (a / g) rest := ih h'
          have hg' : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast (by omega : 1 ≤ g)
          show 1 ≤ (g : ℚ) * exMa (a / g) rest
          nlinarith [hg', hrest]

set_option maxHeartbeats 1000000 in
/-- A run that does not increase the value, over a nonempty list with all
divisors at least 2, must contain a division. -/
theorem exMa_gt_one_of_run_le {a b : ℕ} {E : List Step} (h : run a E = some b)
    (hle : b ≤ a) (hne : E ≠ []) (hge : ∀ (i : ℕ), i < E.length → ∀ (g : ℕ),
      E[i]? = some (Step.div g) → 2 ≤ g) :
    1 < exMa a E := by
  cases E with
  | nil => simp at hne
  | cons s rest =>
      cases s with
      | add =>
          have h' : run (a + 1) rest = some b := by
            have hh := h
            rw [run_cons] at hh
            unfold nxt at hh
            by_cases hle' : a + 1 ≤ 5
            · simp only [hle', Option.bind_some] at hh
              exact hh
            · simp only [hle', Option.bind_none] at hh
              cases hh
          have hrest : rest ≠ [] := by
            intro hz
            rw [hz] at h'
            simp at h'
            omega
          have hge' : ∀ (i : ℕ), i < rest.length → ∀ (g : ℕ),
              rest[i]? = some (Step.div g) → 2 ≤ g := by
            intro i hi g hg
            exact hge (i + 1) (by rw [List.length_cons]; omega) g (by
              simpa using hg)
          exact exMa_gt_one_of_run_le (a := a + 1) (b := b) (E := rest) h' (by omega : b ≤ a + 1) hrest hge'
      | div g =>
          have hg2 : 2 ≤ g := hge 0 (by rw [List.length_cons]; omega) g (by simp)
          have hge' : ∀ (i : ℕ), i < rest.length → ∀ (gg : ℕ),
              rest[i]? = some (Step.div gg) → 2 ≤ gg := by
            intro i hi gg hgg
            exact hge (i + 1) (by rw [List.length_cons]; omega) gg (by
              simpa using hgg)
          have hge1 : 1 ≤ exMa (a / g) rest := exMa_ge_one hge'
          have hg' : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg2
          show 1 < (g : ℚ) * exMa (a / g) rest
          nlinarith [hg', hge1]

/-! ## Pair folding and the `Aff` of a join -/

set_option maxHeartbeats 1000000 in
/-- The pair-accumulator step matching `Aff.comp`. -/
def fstep (acc : ℚ × ℚ) (q : ℚ × ℚ) : ℚ × ℚ := (acc.1 + acc.2 * q.1, acc.2 * q.2)

@[simp] theorem fstep_zero_one {q : ℚ × ℚ} : fstep (0, 1) q = q := by
  cases q
  simp [fstep]

set_option maxHeartbeats 1000000 in
theorem pair_fold_scale : ∀ {K M : ℚ} {Q : List (ℚ × ℚ)},
    Q.foldl fstep (K, M) =
      (K + M * (Q.foldl fstep (0, 1)).1, M * (Q.foldl fstep (0, 1)).2) := by
  intro K M Q
  induction Q generalizing K M with
  | nil => simp [fstep]
  | cons q rest ih =>
      rw [List.foldl_cons]
      rw [List.foldl_cons]
      simp only [fstep]
      have h1 := ih (K := K + M * q.1) (M := M * q.2)
      rw [h1]
      rw [show (0 + 1 * q.1, 1 * q.2) = q by cases q; ring]
      have h2 : rest.foldl fstep q =
          (q.1 + q.2 * (rest.foldl fstep (0, 1)).1, q.2 * (rest.foldl fstep (0, 1)).2) :=
        ih (K := q.1) (M := q.2)
      rw [h2]
      cases q
      ring

set_option maxHeartbeats 1000000 in
theorem pair_fold_eq_join {L : List (List Step)} (h : ∀ E ∈ L, run 1 E = some 1) :
    (L.map (fun E => (exKa 1 E, exMa 1 E))).foldl fstep (0, 1) =
      (exKa 1 L.flatten, exMa 1 L.flatten) := by
  induction L with
  | nil => simp [exKa, exMa]
  | cons E rest ih =>
      have hr : ∀ F ∈ rest, run 1 F = some 1 := by
        intro F hF; exact h F (by simp [hF])
      have hE : run 1 E = some 1 := h E (by simp)
      have hEsl : epsSlope 1 E = 1 := epsSlope_run hE
      rw [List.flatten_cons, List.map_cons, List.foldl_cons, fstep_zero_one]
      rw [pair_fold_scale]
      have hIH := ih hr
      rw [hIH]
      rw [exKa_append, exMa_append, hEsl]

set_option maxHeartbeats 1000000 in
theorem aff_fold_eq_pair_fold {ls : List Aff} (base : Aff) :
    (ls.foldl Aff.comp base).K =
      ((ls.map (fun f => (f.K, f.M))).foldl fstep (base.K, base.M)).1 ∧
    (ls.foldl Aff.comp base).M =
      ((ls.map (fun f => (f.K, f.M))).foldl fstep (base.K, base.M)).2 := by
  induction ls generalizing base with
  | nil => simp [fstep]
  | cons f rest ih =>
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      have := ih (base := Aff.comp base f)
      rw [this.1, this.2]
      constructor
      · rfl
      · rfl

set_option maxHeartbeats 1000000 in
/-- The `Aff` of a single excursion. -/
def excursionAff (E : List Step) (h : 1 < exMa 1 E) : Aff := ⟨exKa 1 E, exMa 1 E, h⟩

set_option maxHeartbeats 1000000 in
/-- The list of `Aff`s of a list of excursions. -/
def excursionAffList {L : List (List Step)} (hM : ∀ E ∈ L, 1 < exMa 1 E) : List Aff :=
  L.attach.map (fun p => excursionAff p.1 (hM p.1 p.2))

set_option maxHeartbeats 1000000 in
theorem excursionAffList_KM {L : List (List Step)} {hM : ∀ E ∈ L, 1 < exMa 1 E} :
    (excursionAffList hM).map (fun f => (f.K, f.M)) =
      L.map (fun E => (exKa 1 E, exMa 1 E)) := by
  induction L with
  | nil => rfl
  | cons E rest ih =>
      simp [excursionAffList, excursionAff]

set_option maxHeartbeats 1000000 in
theorem mem_excursionAffList {L : List (List Step)} {hM : ∀ E ∈ L, 1 < exMa 1 E}
    {E : List Step} (hE : E ∈ L) :
    excursionAff E (hM E hE) ∈ excursionAffList hM := by
  unfold excursionAffList
  rw [List.mem_map]
  exact ⟨⟨E, hE⟩, by simp, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The fixed point of the excursion `Aff`-fold equals the fixed point of the
join, and the fold preserves lower bounds. -/
theorem cycle_fp_ge {L : List (List Step)} (hM : ∀ E ∈ L, 1 < exMa 1 E)
    (h : ∀ E ∈ L, run 1 E = some 1) (hL : L ≠ []) (c : ℚ)
    (hfp : ∀ E ∈ L, c ≤ -exKa 1 E / (exMa 1 E - 1)) :
    c ≤ -exKa 1 L.flatten / (exMa 1 L.flatten - 1) := by
  cases L with
  | nil => exfalso; exact absurd rfl hL
  | cons E₁ rest =>
    let hMtail : ∀ F ∈ rest, 1 < exMa 1 F := fun F hF => hM F (by simp [hF])
    have hb : c ≤ (excursionAff E₁ (hM E₁ (by simp))).fp := by
      dsimp [Aff.fp, excursionAff]
      exact hfp E₁ (by simp)
    have htail : ∀ f ∈ excursionAffList (L := rest) hMtail, c ≤ f.fp := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      dsimp [Aff.fp, excursionAff]
      exact hfp p.1 (by simp [p.2])
    have hfold := Aff.fold_fp_ge (excursionAffList (L := rest) hMtail) c htail
      (excursionAff E₁ (hM E₁ (by simp))) hb
    have hfp_eq : ((excursionAffList (L := rest) hMtail).foldl Aff.comp
        (excursionAff E₁ (hM E₁ (by simp)))).fp =
        -exKa 1 (E₁ :: rest).flatten / (exMa 1 (E₁ :: rest).flatten - 1) := by
      unfold Aff.fp
      have hKM := aff_fold_eq_pair_fold (base := excursionAff E₁ (hM E₁ (by simp)))
        (ls := excursionAffList (L := rest) hMtail)
      rw [hKM.1, hKM.2]
      rw [excursionAffList_KM (L := rest) (hM := hMtail)]
      dsimp [excursionAff]
      have hscale := pair_fold_scale (K := exKa 1 E₁) (M := exMa 1 E₁)
        (Q := rest.map (fun E => (exKa 1 E, exMa 1 E)))
      rw [hscale]
      have hr : ∀ F ∈ rest, run 1 F = some 1 := fun F hF => h F (by simp [hF])
      have hjoin := pair_fold_eq_join hr
      rw [hjoin]
      have hE1 : run 1 E₁ = some 1 := h E₁ (by simp)
      have hEsl : epsSlope 1 E₁ = 1 := epsSlope_run hE1
      rw [exKa_append, exMa_append, hEsl]
    rw [← hfp_eq]
    exact hfold

set_option maxHeartbeats 1000000 in
/-- The same, for upper bounds. -/
theorem cycle_fp_le {L : List (List Step)} (hM : ∀ E ∈ L, 1 < exMa 1 E)
    (h : ∀ E ∈ L, run 1 E = some 1) (hL : L ≠ []) (c : ℚ)
    (hfp : ∀ E ∈ L, -exKa 1 E / (exMa 1 E - 1) ≤ c) :
    -exKa 1 L.flatten / (exMa 1 L.flatten - 1) ≤ c := by
  cases L with
  | nil => exfalso; exact absurd rfl hL
  | cons E₁ rest =>
    let hMtail : ∀ F ∈ rest, 1 < exMa 1 F := fun F hF => hM F (by simp [hF])
    have hb : (excursionAff E₁ (hM E₁ (by simp))).fp ≤ c := by
      dsimp [Aff.fp, excursionAff]
      exact hfp E₁ (by simp)
    have htail : ∀ f ∈ excursionAffList (L := rest) hMtail, f.fp ≤ c := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      dsimp [Aff.fp, excursionAff]
      exact hfp p.1 (by simp [p.2])
    have hfold := Aff.fold_fp_le (excursionAffList (L := rest) hMtail) c htail
      (excursionAff E₁ (hM E₁ (by simp))) hb
    have hfp_eq : ((excursionAffList (L := rest) hMtail).foldl Aff.comp
        (excursionAff E₁ (hM E₁ (by simp)))).fp =
        -exKa 1 (E₁ :: rest).flatten / (exMa 1 (E₁ :: rest).flatten - 1) := by
      unfold Aff.fp
      have hKM := aff_fold_eq_pair_fold (base := excursionAff E₁ (hM E₁ (by simp)))
        (ls := excursionAffList (L := rest) hMtail)
      rw [hKM.1, hKM.2]
      rw [excursionAffList_KM (L := rest) (hM := hMtail)]
      dsimp [excursionAff]
      have hscale := pair_fold_scale (K := exKa 1 E₁) (M := exMa 1 E₁)
        (Q := rest.map (fun E => (exKa 1 E, exMa 1 E)))
      rw [hscale]
      have hr : ∀ F ∈ rest, run 1 F = some 1 := fun F hF => h F (by simp [hF])
      have hjoin := pair_fold_eq_join hr
      rw [hjoin]
      have hE1 : run 1 E₁ = some 1 := h E₁ (by simp)
      have hEsl : epsSlope 1 E₁ = 1 := epsSlope_run hE1
      rw [exKa_append, exMa_append, hEsl]
    rw [← hfp_eq]
    exact hfold

/-! ## The excursion decomposition of a full cycle -/

set_option maxHeartbeats 1000000 in
theorem stepsFrom_append (g : ℕ → ℕ) : ∀ (s n m : ℕ),
    stepsFrom g s (n + m) = stepsFrom g s n ++ stepsFrom g (s + n) m := by
  intro s n m
  induction m generalizing s n with
  | zero =>
      change stepsFrom g s (n + 0) = stepsFrom g s n ++ stepsFrom g (s + n) 0
      simp [stepsFrom]
  | succ m ih =>
      change stepsFrom g s (n + (m + 1)) = stepsFrom g s n ++ stepsFrom g (s + n) (m + 1)
      rw [show n + (m + 1) = n + m + 1 by omega]
      rw [stepsFrom]
      rw [stepsFrom]
      have hIH := ih (s := s + 1) (n := n)
      rw [hIH]
      induction n generalizing s with
      | zero => simp [stepsFrom]
      | succ k ih2 =>
          rw [stepsFrom]
          rw [stepsFrom]
          rw [show (s + 1) + (k + 1) = (s + 1) + 1 + k by omega]
          rw [show s + (k + 1) = (s + 1) + k by omega]
          rw [show (stepOf g s :: stepsFrom g (s + 1) k) ++
              (stepOf g ((s + 1) + k) :: stepsFrom g ((s + 1) + k + 1) m) =
              stepOf g s :: (stepsFrom g (s + 1) k ++
              stepOf g ((s + 1) + k) :: stepsFrom g ((s + 1) + k + 1) m) by rfl]
          congr 1
          exact ih2 (s := s + 1) (ih (s := s + 2) (n := k))

set_option maxHeartbeats 1000000 in
theorem nextOffset_le {T : ℕ} (hT : 0 < T) {a : ℕ → ℕ}
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (h : a (s + n₀) = 1) :
    nextOffset hT ha_per s hs ≤ n₀ :=
  Nat.find_min' (exists_next_one hT ha_per s hs) ⟨hn₀, h⟩

set_option maxHeartbeats 1000000 in
/-- The excursions of a `T`-cycle starting at an `α = 1` class: pairs
`(start, step list)`. -/
noncomputable def excursionStarts {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) : ℕ → List (ℕ × List Step)
  | 0 => []
  | budget + 1 =>
      let n := nextOffset hT ha_per s hs
      if hle : n ≤ budget + 1 then
        (s, stepsFrom g s n) :: excursionStarts hT a g ha_per (s + n) (nextOffset_val hT ha_per s hs) (budget + 1 - n)
      else
        [(s, stepsFrom g s (budget + 1))]
  termination_by budget => budget
  decreasing_by
    have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs
    omega

set_option maxHeartbeats 1000000 in
theorem stepsFrom_join_excursions {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) :
    ∀ (budget : ℕ), stepsFrom g s budget =
      ((excursionStarts hT a g ha_per s hs budget).map Prod.snd).flatten := by
  intro budget
  induction budget using Nat.strong_induction_on generalizing s hs with
  | h budget ih =>
      by_cases hz : budget = 0
      · subst hz
        simp [excursionStarts, stepsFrom]
      · obtain ⟨budget', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        by_cases hle : nextOffset hT ha_per s hs ≤ budget' + 1
        · have hs' : a (s + nextOffset hT ha_per s hs) = 1 := nextOffset_val hT ha_per s hs
          have hsteps : stepsFrom g s (budget' + 1) =
              stepsFrom g s (nextOffset hT ha_per s hs) ++
              stepsFrom g (s + nextOffset hT ha_per s hs) (budget' + 1 - nextOffset hT ha_per s hs) := by
            conv_lhs => rw [show budget' + 1 = nextOffset hT ha_per s hs + (budget' + 1 - nextOffset hT ha_per s hs) by omega]
            exact stepsFrom_append g s (nextOffset hT ha_per s hs) (budget' + 1 - nextOffset hT ha_per s hs)
          have htail := ih (budget' + 1 - nextOffset hT ha_per s hs)
            (by have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs; omega)
            (s := s + nextOffset hT ha_per s hs) hs'
          rw [hsteps]
          rw [excursionStarts]
          rw [dif_pos hle]
          simp only [List.map_cons, List.flatten_cons]
          rw [htail]
        · simp [excursionStarts, hle]

set_option maxHeartbeats 1000000 in
theorem excursionStarts_shape {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) :
    ∀ (budget : ℕ), ∀ p ∈ excursionStarts hT a g ha_per s hs budget,
      stepsFrom g p.1 p.2.length = p.2 := by
  intro budget
  induction budget using Nat.strong_induction_on generalizing s hs with
  | h budget ih =>
      intro p hp
      by_cases hz : budget = 0
      · subst hz
        simp [excursionStarts] at hp
      · obtain ⟨budget', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        by_cases hle : nextOffset hT ha_per s hs ≤ budget' + 1
        · simp [excursionStarts, hle] at hp
          rcases hp with rfl | hp
          · rw [stepsFrom_length]
          · exact ih (budget' + 1 - nextOffset hT ha_per s hs)
              (by have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs; omega)
              (s := s + nextOffset hT ha_per s hs) (nextOffset_val hT ha_per s hs) p hp
        · simp [excursionStarts, hle] at hp
          rcases hp with rfl
          rw [stepsFrom_length]

set_option maxHeartbeats 1000000 in
theorem excursionStarts_start_one {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (ha_per : ∀ r, a (r + T) = a r) (s : ℕ) (hs : a s = 1) :
    ∀ (budget : ℕ), ∀ p ∈ excursionStarts hT a g ha_per s hs budget, a p.1 = 1 := by
  intro budget
  induction budget using Nat.strong_induction_on generalizing s hs with
  | h budget ih =>
      intro p hp
      by_cases hz : budget = 0
      · subst hz
        simp [excursionStarts] at hp
      · obtain ⟨budget', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        by_cases hle : nextOffset hT ha_per s hs ≤ budget' + 1
        · simp [excursionStarts, hle] at hp
          rcases hp with rfl | hp
          · exact hs
          · exact ih (budget' + 1 - nextOffset hT ha_per s hs)
              (by have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs; omega)
              (s := s + nextOffset hT ha_per s hs) (nextOffset_val hT ha_per s hs) p hp
        · simp [excursionStarts, hle] at hp
          rcases hp with rfl
          exact hs

set_option maxHeartbeats 1000000 in
theorem excursion_pair_data {T : ℕ} (hT : 0 < T) (a g : ℕ → ℕ)
    (ha_per : ∀ r, a (r + T) = a r)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (ha5 : ∀ r, a r ≤ 5) (s : ℕ) (hs : a s = 1) :
    ∀ (budget : ℕ), a (s + budget) = 1 →
      ∀ p ∈ excursionStarts hT a g ha_per s hs budget,
        IsExcursion p.2 ∧ Compatible p.2 ∧ 1 < exMa 1 p.2 := by
  intro budget
  induction budget using Nat.strong_induction_on generalizing s hs with
  | h budget ih =>
      intro h1 p hp
      by_cases hz : budget = 0
      · subst hz
        simp [excursionStarts] at hp
      · obtain ⟨budget', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        have hnle : nextOffset hT ha_per s hs ≤ budget' + 1 :=
          nextOffset_le hT ha_per s hs (by omega) h1
        by_cases hle : nextOffset hT ha_per s hs ≤ budget' + 1
        · simp [excursionStarts, hle] at hp
          rcases hp with rfl | hp
          · have hrun : run 1 (stepsFrom g s (nextOffset hT ha_per s hs)) = some 1 := by
              have h := run_stepsFrom (a := a) (g := g) (r := s) (n := nextOffset hT ha_per s hs)
                (by intro j _; exact ha5 (s + j + 1))
                (by intro j _; have := hstep (s + j); simpa [Nat.add_assoc] using this)
              rw [hs] at h
              rw [nextOffset_val hT ha_per s hs] at h
              exact h
            refine ⟨isExcursion_stepsFrom hT ha_per hstep h4 ha5 s hs, ?_, ?_⟩
            · exact ⟨s, compatibleAt_stepsFrom hclass s (nextOffset hT ha_per s hs)⟩
            · exact exMa_gt_one_of_run_le (a := 1) (b := 1)
                (E := stepsFrom g s (nextOffset hT ha_per s hs)) hrun
                (by norm_num)
                (by
                  intro hz
                  have hlen := stepsFrom_length g s (nextOffset hT ha_per s hs)
                  rw [hz] at hlen
                  simp at hlen
                  have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs
                  omega)
                (by simpa [stepsFrom_length] using
                  (divs_ge_two_stepsFrom hstep s (nextOffset hT ha_per s hs)))
          · have h1' : a (s + nextOffset hT ha_per s hs + (budget' + 1 - nextOffset hT ha_per s hs)) = 1 := by
              have he : s + nextOffset hT ha_per s hs + (budget' + 1 - nextOffset hT ha_per s hs) = s + (budget' + 1) := by omega
              rwa [he]
            exact ih (budget' + 1 - nextOffset hT ha_per s hs)
              (by have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs; omega)
              (s := s + nextOffset hT ha_per s hs) (nextOffset_val hT ha_per s hs) h1' p hp
        · have hn : nextOffset hT ha_per s hs = budget' + 1 := by omega
          simp [excursionStarts, hle] at hp
          rcases hp with rfl
          rw [← hn]
          have hrun : run 1 (stepsFrom g s (nextOffset hT ha_per s hs)) = some 1 := by
            have h := run_stepsFrom (a := a) (g := g) (r := s) (n := nextOffset hT ha_per s hs)
              (by intro j _; exact ha5 (s + j + 1))
              (by intro j _; have := hstep (s + j); simpa [Nat.add_assoc] using this)
            rw [hs] at h
            rw [nextOffset_val hT ha_per s hs] at h
            exact h
          refine ⟨isExcursion_stepsFrom hT ha_per hstep h4 ha5 s hs, ?_, ?_⟩
          · exact ⟨s, compatibleAt_stepsFrom hclass s (nextOffset hT ha_per s hs)⟩
          · exact exMa_gt_one_of_run_le (a := 1) (b := 1)
              (E := stepsFrom g s (nextOffset hT ha_per s hs)) hrun
              (by norm_num)
              (by
                intro hz
                have hlen := stepsFrom_length g s (nextOffset hT ha_per s hs)
                rw [hz] at hlen
                simp at hlen
                have hn : 0 < nextOffset hT ha_per s hs := nextOffset_pos hT ha_per s hs
                omega)
              (by simpa [stepsFrom_length] using
                (divs_ge_two_stepsFrom hstep s (nextOffset hT ha_per s hs)))

/-! ## The fixed points of the five excursions -/

set_option maxHeartbeats 1000000 in
theorem excursion_fp_ge_neg47over9 {E : List Step} (hE : IsExcursion E) (hC : Compatible E) :
    -(47/9 : ℚ) ≤ -exKa 1 E / (exMa 1 E - 1) := by
  rcases excursion_classification E hE hC with h | h | h | h | h
  · subst h; norm_num [exKa, exMa, S1]
  · subst h; norm_num [exKa, exMa, S2]
  · subst h; norm_num [exKa, exMa, S3]
  · subst h; norm_num [exKa, exMa, S6]
  · subst h; norm_num [exKa, exMa, S5]

set_option maxHeartbeats 1000000 in
theorem excursion_fp_le_neg4 {E : List Step} (hE : IsExcursion E) (hC : Compatible E) :
    -exKa 1 E / (exMa 1 E - 1) ≤ -4 := by
  rcases excursion_classification E hE hC with h | h | h | h | h
  · subst h; norm_num [exKa, exMa, S1]
  · subst h; norm_num [exKa, exMa, S2]
  · subst h; norm_num [exKa, exMa, S3]
  · subst h; norm_num [exKa, exMa, S6]
  · subst h; norm_num [exKa, exMa, S5]

set_option maxHeartbeats 1000000 in
theorem excursion_fp_ge_neg5_of_not_S5 {E : List Step} (hE : IsExcursion E) (hC : Compatible E)
    (hne : E ≠ S5) :
    -5 ≤ -exKa 1 E / (exMa 1 E - 1) := by
  rcases excursion_classification E hE hC with h | h | h | h | h
  · subst h; norm_num [exKa, exMa, S1]
  · subst h; norm_num [exKa, exMa, S2]
  · subst h; norm_num [exKa, exMa, S3]
  · subst h; norm_num [exKa, exMa, S6]
  · exact absurd h hne

/-! ## The prefix run and the `S5` excursion -/

set_option maxHeartbeats 1000000 in
theorem run_prefix_stepsFrom {a g : ℕ → ℕ} {s n i : ℕ} (hs : a s = 1)
    (h6 : ∀ j, j < i → a (s + j + 1) ≤ 5)
    (hstep : ∀ j, j < i →
      (g (s + j) = 1 ∧ a (s + j + 1) = a (s + j) + 1) ∨
      (1 < g (s + j) ∧ a (s + j) = a (s + j + 1) * g (s + j)))
    (hi : i ≤ n) :
    run 1 ((stepsFrom g s n).take i) = some (a (s + i)) := by
  rw [stepsFrom_take g i n s hi]
  have h := run_stepsFrom (a := a) (g := g) (r := s) (n := i) h6 hstep
  rw [hs] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem S5_value_five' {a g : ℕ → ℕ} {s : ℕ} {E : List Step}
    (hs : a s = 1) (h6 : ∀ j, j < 7 → a (s + j + 1) ≤ 5)
    (hstep' : ∀ j, j < 7 → (g (s + j) = 1 ∧ a (s + j + 1) = a (s + j) + 1) ∨
      (1 < g (s + j) ∧ a (s + j) = a (s + j + 1) * g (s + j)))
    (hshape : stepsFrom g s E.length = E) (hE : E = S5) :
    a (s + 7) = 5 := by
  have hlen : E.length = 8 := by rw [hE]; rfl
  rw [hlen] at hshape
  rw [hE] at hshape
  have hrun : run 1 ((stepsFrom g s 8).take 7) = some (a (s + 7)) :=
    run_prefix_stepsFrom (a := a) (g := g) (s := s) (n := 8) (i := 7) hs h6 hstep' (by norm_num)
  rw [hshape] at hrun
  have h5 : run 1 (S5.take 7) = some 5 := by decide
  rw [h5] at hrun
  exact (Option.some.inj hrun).symm

/-! ## The excess at an `alpha = 1` class is the fixed point of the cycle -/

set_option maxHeartbeats 1000000 in
theorem eps_eq_fp {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ} {ε : ℕ → ℚ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (hε : ∀ r, (g r = 1 ∧ ε (r + 1) = ε r - 1 - (a r : ℚ)) ∨
               (1 < g r ∧ ε (r + 1) = (ε r - (a r : ℚ)) / (g r : ℚ)))
    (hεper : ∀ r, ε (r + T) = ε r)
    (ha5 : ∀ r, a r ≤ 5) (s : ℕ) (hs : a s = 1) :
    ε s = -exKa 1 (stepsFrom g s T) / (exMa 1 (stepsFrom g s T) - 1) := by
  have hstep' : ∀ i, i < T → (g (s + i) = 1 ∧ a (s + i + 1) = a (s + i) + 1) ∨
      (1 < g (s + i) ∧ a (s + i) = a (s + i + 1) * g (s + i)) := by
    intro i _
    have := hstep (s + i)
    simpa [Nat.add_assoc] using this
  have hε' : ∀ i, i < T → (g (s + i) = 1 ∧ ε (s + i + 1) = ε (s + i) - 1 - (a (s + i) : ℚ)) ∨
      (1 < g (s + i) ∧ ε (s + i + 1) = (ε (s + i) - (a (s + i) : ℚ)) / (g (s + i) : ℚ)) := by
    intro i _
    have := hε (s + i)
    simpa [Nat.add_assoc] using this
  have h1 := epsRunQ_stepsFrom (a := a) (g := g) (ε := ε) (r := s) (n := T) hstep' hε'
  have h2 : epsRunQ (ε s) 1 (stepsFrom g s T) = ε s := by
    have h1' : epsRunQ (ε s) (a s) (stepsFrom g s T) = ε (s + T) := h1
    rw [hs, hεper s] at h1'
    simpa [hs] using h1'
  have h3 : epsRunQ (ε s) 1 (stepsFrom g s T) =
      (ε s - exKa 1 (stepsFrom g s T)) / exMa 1 (stepsFrom g s T) :=
    epsRunQ_affine (ε s) 1 (noZeroDiv_stepsFrom (g_ne_zero_of_class hclass) s T)
  have hx : ε s = (ε s - exKa 1 (stepsFrom g s T)) / exMa 1 (stepsFrom g s T) := by
    rw [h3] at h2
    exact h2.symm
  have hMpos : 0 < exMa 1 (stepsFrom g s T) :=
    exMa_pos (noZeroDiv_stepsFrom (g_ne_zero_of_class hclass) s T)
  have hMne : exMa 1 (stepsFrom g s T) ≠ 0 := ne_of_gt hMpos
  have hMgt : 1 < exMa 1 (stepsFrom g s T) := by
    have hrun : run 1 (stepsFrom g s T) = some 1 := by
      have h := run_stepsFrom (a := a) (g := g) (r := s) (n := T)
        (by intro j _; exact ha5 (s + j + 1))
        (by intro j _; have := hstep (s + j); simpa [Nat.add_assoc] using this)
      rw [hs] at h
      rw [ha_per s] at h
      rw [hs] at h
      exact h
    exact exMa_gt_one_of_run_le (a := 1) (b := 1) (E := stepsFrom g s T) hrun (by norm_num)
      (by
        intro hz
        have hlen := stepsFrom_length g s T
        rw [hz] at hlen
        simp at hlen
        omega)
      (by simpa [stepsFrom_length] using (divs_ge_two_stepsFrom hstep s T))
  have hM1ne : exMa 1 (stepsFrom g s T) - 1 ≠ 0 := by linarith
  have hmult : ε s * exMa 1 (stepsFrom g s T) = ε s - exKa 1 (stepsFrom g s T) := by
    exact ((div_eq_iff hMne).mp hx.symm).symm
  have hsub : ε s * (exMa 1 (stepsFrom g s T) - 1) = -exKa 1 (stepsFrom g s T) := by
    linarith
  exact ((div_eq_iff hM1ne).mpr (by linarith [hsub])).symm

/-! ## The main `M <= 5` assembly -/

set_option maxHeartbeats 1000000 in
theorem d1_reset_M_le_5 {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ} {ε : ℕ → ℚ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (hpos : ∀ r, 1 ≤ a r)
    (ha5 : ∀ r, a r ≤ 5)
    (hε : ∀ r, (g r = 1 ∧ ε (r + 1) = ε r - 1 - (a r : ℚ)) ∨
               (1 < g r ∧ ε (r + 1) = (ε r - (a r : ℚ)) / (g r : ℚ)))
    (hεper : ∀ r, ε (r + T) = ε r)
    (R : ℤ) (c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R)
    (hseed : (R : ℚ) * (a 0 : ℚ) + 2 * (a 0 : ℚ) + ε 0 = (c : ℚ) * (R : ℚ) + (d : ℚ)) :
    ∃ r, r < T ∧ (R : ℚ) * (a r : ℚ) + ε r = 0 := by
  have hL1 := L1_root hT ha_per hstep hclass h4 hpos ha5
  have ha0 : a 0 = 2 := hL1.1
  have hT1 : a (T - 1) = 1 := hL1.2
  -- the step at `T-1` is an addition
  have hgT1 : g (T - 1) = 1 := by
    rcases hstep (T - 1) with ⟨hg, _⟩ | ⟨hg, _⟩
    · exact hg
    · have hc := hclass (T - 1)
      rcases hc with hc | hc
      · omega
      · have hd1 : Nat.gcd T (T + 1) ∣ T := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd T (T + 1) ∣ T + 1 := Nat.gcd_dvd_right _ _
        have hsub : Nat.gcd T (T + 1) ∣ 1 := by
          simpa using (Nat.dvd_sub hd2 hd1)
        have hg' : g (T - 1) ∣ Nat.gcd T (T + 1) := by
          simpa [show T - 1 + 2 = T + 1 by omega] using hc
        have : g (T - 1) = 1 := Nat.dvd_one.mp (dvd_trans hg' hsub)
        omega
  -- eps_0 = eps (T-1) - 2
  have hε0 : ε 0 = ε (T - 1) - 2 := by
    have he := hε (T - 1)
    rcases he with ⟨hg, he⟩ | ⟨h1, _⟩
    · have heT : ε T = ε (T - 1) - 1 - (a (T - 1) : ℚ) := by
        simpa [show T - 1 + 1 = T by omega] using he
      have hper : ε T = ε 0 := by
        have h := hεper 0
        simpa [Nat.add_comm] using h
      rw [hper, hT1] at heT
      norm_num at heT
      linarith
    · omega
  -- the excursion list from T-1
  let L := excursionStarts hT a g ha_per (T - 1) hT1 T
  have hLjoin : stepsFrom g (T - 1) T = ((L.map Prod.snd).flatten) :=
    stepsFrom_join_excursions hT a g ha_per (T - 1) hT1 T
  have hend : a (T - 1 + T) = 1 := by
    rw [ha_per (T - 1)]
    exact hT1
  have hdata : ∀ p ∈ L, IsExcursion p.2 ∧ Compatible p.2 ∧ 1 < exMa 1 p.2 :=
    excursion_pair_data hT a g ha_per hstep hclass h4 ha5 (T - 1) hT1 T hend
  have hrun : ∀ E ∈ L.map Prod.snd, run 1 E = some 1 := by
    intro E hE
    rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
    exact (hdata p hp).1.2.1
  have hM : ∀ E ∈ L.map Prod.snd, 1 < exMa 1 E := by
    intro E hE
    rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
    exact (hdata p hp).2.2
  have hLne : L.map Prod.snd ≠ [] := by
    intro hz
    have h := stepsFrom_join_excursions hT a g ha_per (T - 1) hT1 T
    rw [hz] at h
    have hlen := stepsFrom_length g (T - 1) T
    rw [h] at hlen
    simp at hlen
    omega
  have hfp : ε (T - 1) = -exKa 1 (stepsFrom g (T - 1) T) / (exMa 1 (stepsFrom g (T - 1) T) - 1) :=
    eps_eq_fp hT ha_per hclass hstep hε hεper ha5 (T - 1) hT1
  have hseed' : (R : ℚ) * 2 + 4 + ε 0 = (c : ℚ) * (R : ℚ) + (d : ℚ) := by
    rw [ha0] at hseed
    norm_num at hseed ⊢
    exact hseed
  by_cases h5 : ∃ r, a r = 5
  · -- Case A: an `alpha = 5` class exists
    have hge_low : -(47/9 : ℚ) ≤ ε (T - 1) := by
      have hcyc := cycle_fp_ge (L := L.map Prod.snd) hM hrun hLne (-(47/9 : ℚ)) (by
        intro E hE
        rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
        exact excursion_fp_ge_neg47over9 (hdata p hp).1 (hdata p hp).2.1)
      rw [hLjoin] at hfp
      rw [← hfp] at hcyc
      exact hcyc
    have hle_hi : ε (T - 1) ≤ -4 := by
      have hcyc := cycle_fp_le (L := L.map Prod.snd) hM hrun hLne (-4) (by
        intro E hE
        rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
        exact excursion_fp_le_neg4 (hdata p hp).1 (hdata p hp).2.1)
      rw [hLjoin] at hfp
      rw [← hfp] at hcyc
      exact hcyc
    have hloA : -(65/9 : ℚ) ≤ ε 0 := by
      have : -(47/9 : ℚ) - 2 ≤ ε (T - 1) - 2 := by linarith
      linarith
    have hhiA : ε 0 ≤ -6 := by
      have : ε (T - 1) - 2 ≤ -6 := by linarith
      linarith
    have hfin := seed_final_le (ε 0) R c d hc hd hR hloA hhiA hseed'
    refine ⟨T - 1, by omega, ?_⟩
    rw [hT1]
    norm_num
    have : ε (T - 1) = ε 0 + 2 := by linarith
    rw [this]
    linarith
  · -- Case B: no `alpha = 5` class
    have hno5 : ∀ r, a r ≠ 5 := by
      push_neg at h5
      exact h5
    have hge_low : -5 ≤ ε (T - 1) := by
      have hcyc := cycle_fp_ge (L := L.map Prod.snd) hM hrun hLne (-5) (by
        intro E hE
        rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
        have hEne : p.2 ≠ S5 := by
          intro hz
          have hv := S5_value_five' (a := a) (g := g) (s := p.1) (E := p.2)
            (excursionStarts_start_one hT a g ha_per (T - 1) hT1 T p hp)
            (by intro j _; exact ha5 (p.1 + j + 1))
            (by intro j _; have := hstep (p.1 + j); simpa [Nat.add_assoc] using this)
            (excursionStarts_shape hT a g ha_per (T - 1) hT1 T p hp) hz
          exact hno5 (p.1 + 7) hv
        exact excursion_fp_ge_neg5_of_not_S5 (hdata p hp).1 (hdata p hp).2.1 hEne)
      rw [hLjoin] at hfp
      rw [← hfp] at hcyc
      exact hcyc
    have hle_hi : ε (T - 1) ≤ -4 := by
      have hcyc := cycle_fp_le (L := L.map Prod.snd) hM hrun hLne (-4) (by
        intro E hE
        rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
        exact excursion_fp_le_neg4 (hdata p hp).1 (hdata p hp).2.1)
      rw [hLjoin] at hfp
      rw [← hfp] at hcyc
      exact hcyc
    have hlo : -7 ≤ ε 0 := by
      have : -5 - 2 ≤ ε (T - 1) - 2 := by linarith
      linarith
    have hhi : ε 0 ≤ -6 := by
      have : ε (T - 1) - 2 ≤ -6 := by linarith
      linarith
    have hfin := seed_final (ε 0) R c d hc hd hR hlo hhi hseed'
    refine ⟨T - 1, by omega, ?_⟩
    rw [hT1]
    norm_num
    have : ε (T - 1) = ε 0 + 2 := by linarith
    rw [this]
    linarith

/-! ## The `M = 6` branch -/

set_option maxHeartbeats 1000000 in
/-- The forward 4-cycle pattern `(6,3,4,5)`. -/
def pat4 (i : ℕ) : ℕ := match i % 4 with | 0 => 6 | 1 => 3 | 2 => 4 | _ => 5

set_option maxHeartbeats 1000000 in
/-- The backward 4-cycle pattern `(6,5,4,3)`. -/
def patB (i : ℕ) : ℕ := match i % 4 with | 0 => 6 | 1 => 5 | 2 => 4 | _ => 3

set_option maxHeartbeats 1000000 in
/-- `(i + 1) % 4` from `i % 4`. -/
theorem mod_succ {i j : ℕ} (h : i % 4 = j) : (i + 1) % 4 = (j + 1) % 4 := by
  rw [Nat.add_mod, h]

set_option maxHeartbeats 1000000 in
theorem six_back_pattern {a g : ℕ → ℕ}
    (ha6 : ∀ r, a r ≤ 6)
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    {r T : ℕ} (hr : a r = 6) (hper : ∀ x, a (x + T) = a x) :
    ∀ i, i ≤ T → a (r + T - i) = patB (i % 4) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      by_cases hz : i = 0
      · subst hz
        change a (r + T - 0) = patB (0 % 4)
        rw [show r + T - 0 = r + T by omega]
        rw [hper r]
        simpa [patB] using hr
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        have hi' : i' ≤ T := by omega
        have hval : a (r + T - i') = patB (i' % 4) := ih i' (by omega) hi'
        let c := r + T - (i' + 1)
        have hcsucc : c + 1 = r + T - i' := by omega
        rcases hstep c with ⟨hg, ha⟩ | ⟨hg, ha⟩
        · -- addition
          have hc : a c = a (c + 1) - 1 := by omega
          rw [hcsucc] at hc
          rw [hc, hval]
          have hsucc : (i' + 1) % 4 = (i' % 4 + 1) % 4 := by rw [Nat.add_mod]
          by_cases hmod3 : i' % 4 = 3
          · exfalso
            have hm1 : (i' - 1) % 4 = 2 := by omega
            have hm2 : (i' - 2) % 4 = 1 := by omega
            have hm3 : (i' - 3) % 4 = 0 := by omega
            by_cases hb : i' + 1 ≤ r + T
            · have hival1 : a (r + T - (i' - 1)) = patB ((i' - 1) % 4) := ih (i' - 1) (by omega) (by omega)
              have hival2 : a (r + T - (i' - 2)) = patB ((i' - 2) % 4) := ih (i' - 2) (by omega) (by omega)
              have hival3 : a (r + T - (i' - 3)) = patB ((i' - 3) % 4) := ih (i' - 3) (by omega) (by omega)
              have he1 : r + T - (i' - 1) = c + 2 := by omega
              have he2 : r + T - (i' - 2) = c + 3 := by omega
              have he3 : r + T - (i' - 3) = c + 4 := by omega
              have hval1 : a (c + 1) = 3 := by
                rw [hcsucc, hval, hmod3]
                norm_num [patB]
              have hval2 : a (c + 2) = 4 := by
                rw [he1, hm1] at hival1
                norm_num [patB] at hival1 ⊢
                exact hival1
              have hval3 : a (c + 3) = 5 := by
                rw [he2, hm2] at hival2
                norm_num [patB] at hival2 ⊢
                exact hival2
              have hval4 : a (c + 4) = 6 := by
                rw [he3, hm3] at hival3
                norm_num [patB] at hival3 ⊢
                exact hival3
              have hgc1 : g (c + 1) = 1 := by
                rcases hstep (c + 1) with ⟨hg1, _⟩ | ⟨hg1, ha1⟩
                · exact hg1
                · rw [hval1, hval2] at ha1
                  nlinarith [hg1]
              have hgc2 : g (c + 2) = 1 := by
                rcases hstep (c + 2) with ⟨hg2, _⟩ | ⟨hg2, ha2⟩
                · exact hg2
                · rw [hval2, hval3] at ha2
                  nlinarith [hg2]
              have hgc3 : g (c + 3) = 1 := by
                rcases hstep (c + 3) with ⟨hg3, _⟩ | ⟨hg3, ha3⟩
                · exact hg3
                · rw [hval3, hval4] at ha3
                  nlinarith [hg3]
              exact h4 c ⟨hg, hgc1, hgc2, hgc3⟩
            · have hrt : r + T = i' := by omega
              have hr0' : r = 0 := by omega
              have hv1 : a 0 = 3 := by
                have := ih i' (by omega) hi'
                have he : r + T - i' = 0 := by omega
                rw [he] at this
                rw [hmod3] at this
                norm_num [patB] at this ⊢
                exact this
              have hv2 : a 0 = 6 := by
                simpa [hr0'] using hr
              rw [hv2] at hv1
              norm_num at hv1
          · have him : i' % 4 < 4 := Nat.mod_lt i' (by norm_num)
            interval_cases (i' % 4)
            · norm_num at hsucc
              rw [hsucc]
              norm_num [patB]
            · norm_num at hsucc
              rw [hsucc]
              norm_num [patB]
            · norm_num at hsucc
              rw [hsucc]
              norm_num [patB]
            · omega
        · -- division
          have hc : a c = a (c + 1) * g c := ha
          rw [hcsucc] at hc
          rw [hc, hval]
          have hsucc : (i' + 1) % 4 = (i' % 4 + 1) % 4 := by rw [Nat.add_mod]
          by_cases hmod3 : i' % 4 = 3
          · have hle := ha6 c
            rw [hc] at hle
            rw [hval, hmod3] at hle
            norm_num [patB] at hle
            rw [hsucc, hmod3]
            norm_num [patB]
            omega
          · have him : i' % 4 < 4 := Nat.mod_lt i' (by norm_num)
            interval_cases (i' % 4)
            · exfalso
              have hle := ha6 c
              rw [hc] at hle
              rw [hval] at hle
              norm_num [patB] at hle
              nlinarith [hg]
            · exfalso
              have hle := ha6 c
              rw [hc] at hle
              rw [hval] at hle
              norm_num [patB] at hle
              nlinarith [hg]
            · exfalso
              have hle := ha6 c
              rw [hc] at hle
              rw [hval] at hle
              norm_num [patB] at hle
              nlinarith [hg]
            · omega

set_option maxHeartbeats 1000000 in
theorem add_mod_mul {r T i : ℕ} : r + i % T + i / T * T = r + i := by
  rw [Nat.add_assoc]
  rw [show i % T + i / T * T = i by rw [Nat.mul_comm]; exact Nat.mod_add_div i T]

set_option maxHeartbeats 1000000 in
theorem seed_arith_M6_four {R : ℤ} (c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R)
    (hseed : (R : ℚ) * 4 + 8 + (-25 : ℚ) = (c : ℚ) * (R : ℚ) + (d : ℚ)) : False := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · have h : R * 4 + 8 + Int.negSucc 24 = R := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega
  · have h : R * 4 + 8 + Int.negSucc 24 = R + 2 := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega
  · have h : R * 4 + 8 + Int.negSucc 24 = 2 * R := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega
  · have h : R * 4 + 8 + Int.negSucc 24 = 2 * R + 2 := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega

set_option maxHeartbeats 1000000 in
theorem seed_arith_M6_six {R : ℤ} (c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R)
    (hseed : (R : ℚ) * 6 + 12 + (-36 : ℚ) = (c : ℚ) * (R : ℚ) + (d : ℚ)) : R = 6 := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · have h : R * 6 + 12 + Int.negSucc 35 = R := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega
  · have h : R * 6 + 12 + Int.negSucc 35 = R + 2 := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega
  · have h : R * 6 + 12 + Int.negSucc 35 = 2 * R := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega
  · have h : R * 6 + 12 + Int.negSucc 35 = 2 * R + 2 := by
      norm_num at hseed ⊢
      exact_mod_cast hseed
    omega

set_option maxHeartbeats 1000000 in
theorem sub_sub_self {r T i : ℕ} (h : i ≤ T) : r + T - (T - i) = r + i := by omega

set_option maxHeartbeats 1000000 in
theorem mod4_even {r : ℕ} (h : r % 2 = 0) : r % 4 = 0 ∨ r % 4 = 2 := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  by_cases hq' : q % 2 = 0
  · left
    obtain ⟨q', hq''⟩ := Nat.dvd_of_mod_eq_zero hq'
    rw [hq, hq'']
    rw [show 2 * (2 * q') = 4 * q' by omega]
    rw [Nat.mul_mod_right]
  · right
    have hqodd : q % 2 = 1 := by omega
    rw [hq]
    have hrep : 2 * q = 4 * (q / 2) + 2 := by
      rw [show q = 2 * (q / 2) + q % 2 by
        have hm := Nat.mod_add_div q 2
        omega]
      rw [hqodd]
      omega
    rw [hrep]
    omega

set_option maxHeartbeats 1000000 in
theorem mod_sub_zero {T i : ℕ} (hle : i ≤ T) (hT : T % 4 = 0) :
    (T - i) % 4 = (4 - i % 4) % 4 := by
  have hcase : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hcase with h0 | h1 | h2 | h3
  · rw [h0]; norm_num; omega
  · rw [h1]; norm_num; omega
  · rw [h2]; norm_num; omega
  · rw [h3]; norm_num; omega

set_option maxHeartbeats 1000000 in
theorem mod4_sub {T r : ℕ} (hle : r ≤ T) (hT : T % 4 = 0) (h : r % 4 = 0 ∨ r % 4 = 2) :
    (T - r) % 4 = 0 ∨ (T - r) % 4 = 2 := by
  have hmod : (T - r) % 4 = (4 - r % 4) % 4 := mod_sub_zero hle hT
  rcases h with h0 | h2
  · left; rw [hmod, h0]
  · right; rw [hmod, h2]

set_option maxHeartbeats 1000000 in
/-- The full `M = 6` branch of the `d = 1` theorem. -/
theorem d1_reset_M_6 {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ} {ε : ℕ → ℚ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (ha6 : ∀ r, a r ≤ 6)
    (hε : ∀ r, (g r = 1 ∧ ε (r + 1) = ε r - 1 - (a r : ℚ)) ∨
               (1 < g r ∧ ε (r + 1) = (ε r - (a r : ℚ)) / (g r : ℚ)))
    (hεper : ∀ r, ε (r + T) = ε r)
    (h6 : ∃ r, a r = 6)
    (R : ℤ) (c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R)
    (hseed : (R : ℚ) * (a 0 : ℚ) + 2 * (a 0 : ℚ) + ε 0 = (c : ℚ) * (R : ℚ) + (d : ℚ)) :
    ∃ r, r < T ∧ (R : ℚ) * (a r : ℚ) + ε r = 0 := by
  obtain ⟨r₆, hr₆⟩ := h6
  let r := r₆ % T
  have hrlt : r < T := Nat.mod_lt r₆ hT
  have hr : a r = 6 := by
    dsimp [r]
    rw [a_mod ha_per]
    exact hr₆
  have hback := six_back_pattern ha6 hstep h4 hr ha_per
  -- `4 ∣ T`
  have hT4 : T % 4 = 0 := by
    have h1 := hback T le_rfl
    have h2 : a r = patB (T % 4) := by simpa using h1
    rw [hr] at h2
    have hx : T % 4 < 4 := Nat.mod_lt T (by norm_num)
    interval_cases (T % 4)
    · rfl
    · norm_num [patB] at h2
    · norm_num [patB] at h2
    · norm_num [patB] at h2
  have hTdvd : 4 ∣ T := Nat.dvd_of_mod_eq_zero hT4
  -- the forward pattern
  have hfwd : ∀ i, a (r + i) = pat4 (i % 4) := by
    intro i
    let i' := i % T
    have hred : a (r + i) = a (r + i') := by
      have h := a_add_mul ha_per (i / T) (r + i')
      have he : r + i' + i / T * T = r + i := by
        dsimp [i']
        exact add_mod_mul
      rwa [he] at h
    have hback' := hback (T - i') (Nat.sub_le T i')
    have he : r + T - (T - i') = r + i' := sub_sub_self (Nat.mod_lt i hT).le
    have hval : a (r + i') = patB ((T - i') % 4) := by
      rw [he] at hback'
      exact hback'
    rw [hred, hval]
    have hmodrel : (T - i') % 4 = (4 - i' % 4) % 4 := mod_sub_zero (Nat.mod_lt i hT).le hT4
    rw [hmodrel]
    have hi'mod : i' % 4 = i % 4 := by
      rw [Nat.mod_mod_of_dvd]
      exact Nat.dvd_of_mod_eq_zero hT4
    have hj : i' % 4 < 4 := Nat.mod_lt i' (by norm_num)
    interval_cases (i' % 4) <;> rw [← hi'mod] <;> norm_num [patB, pat4]
  -- the step types: `g = 2` at the `6`-classes, `g = 1` elsewhere
  have hgpat : ∀ i, g (r + i) = if i % 4 = 0 then 2 else 1 := by
    intro i
    have haval : a (r + i) = pat4 (i % 4) := hfwd i
    have haval1 : a (r + i + 1) = pat4 ((i + 1) % 4) := hfwd (i + 1)
    by_cases hz : i % 4 = 0
    · have : a (r + i) = 6 := by simpa [hz, pat4] using haval
      have : a (r + i + 1) = 3 := by
        have h1 : (i + 1) % 4 = 1 := by
          have h := mod_succ hz
          norm_num at h
          exact h
        simpa [h1, pat4] using haval1
      rcases hstep (r + i) with ⟨hg, ha⟩ | ⟨hg, ha⟩
      · rw [‹a (r + i) = 6›] at ha
        have := ha6 (r + i + 1)
        omega
      · rw [‹a (r + i) = 6›, ‹a (r + i + 1) = 3›] at ha
        have : g (r + i) = 2 := by omega
        simp [hz, this]
    · rcases hstep (r + i) with ⟨hg, ha⟩ | ⟨hg, ha⟩
      · simp [hz, hg]
      · have hj : i % 4 < 4 := Nat.mod_lt i (by norm_num)
        have hz' : i % 4 ≠ 0 := hz
        have h1gen : (i + 1) % 4 = (i % 4 + 1) % 4 := by rw [Nat.add_mod]
        interval_cases (i % 4)
        · omega
        · norm_num at h1gen
          have : a (r + i) = 3 := by simpa [pat4] using haval
          have : a (r + i + 1) = 4 := by
            simpa [h1gen, pat4] using haval1
          rw [‹a (r + i) = 3›, ‹a (r + i + 1) = 4›] at ha
          nlinarith [hg]
        · norm_num at h1gen
          have : a (r + i) = 4 := by simpa [pat4] using haval
          have : a (r + i + 1) = 5 := by
            simpa [h1gen, pat4] using haval1
          rw [‹a (r + i) = 4›, ‹a (r + i + 1) = 5›] at ha
          nlinarith [hg]
        · norm_num at h1gen
          have : a (r + i) = 5 := by simpa [pat4] using haval
          have : a (r + i + 1) = 6 := by
            simpa [h1gen, pat4] using haval1
          rw [‹a (r + i) = 5›, ‹a (r + i + 1) = 6›] at ha
          nlinarith [hg]
  -- the excess steps along the 4-cycle
  have hεstep : ∀ m, ε (r + 4 * m + 4) = (ε (r + 4 * m) - 36) / 2 := by
    intro m
    let s := r + 4 * m
    have hg0 : g s = 2 := by
      have := hgpat (4 * m)
      have hz : (4 * m) % 4 = 0 := by simpa using (Nat.mul_mod_right 4 m)
      simpa [s, hz] using this
    have hg1 : g (s + 1) = 1 := by
      have := hgpat (4 * m + 1)
      have hz : (4 * m + 1) % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 1) = s + 1 by rfl] at this
      simpa [hz] using this
    have hg2 : g (s + 2) = 1 := by
      have := hgpat (4 * m + 2)
      have hz : (4 * m + 2) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 2) = s + 2 by rfl] at this
      simpa [hz] using this
    have hg3 : g (s + 3) = 1 := by
      have := hgpat (4 * m + 3)
      have hz : (4 * m + 3) % 4 = 3 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 3) = s + 3 by rfl] at this
      simpa [hz] using this
    have ha0v : a s = 6 := by
      have := hfwd (4 * m)
      have hz : (4 * m) % 4 = 0 := by simpa using (Nat.mul_mod_right 4 m)
      simpa [s, hz, pat4] using this
    have ha1v : a (s + 1) = 3 := by
      have := hfwd (4 * m + 1)
      have hz : (4 * m + 1) % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 1) = s + 1 by rfl] at this
      simpa [hz, pat4] using this
    have ha2v : a (s + 2) = 4 := by
      have := hfwd (4 * m + 2)
      have hz : (4 * m + 2) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 2) = s + 2 by rfl] at this
      simpa [hz, pat4] using this
    have ha3v : a (s + 3) = 5 := by
      have := hfwd (4 * m + 3)
      have hz : (4 * m + 3) % 4 = 3 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 3) = s + 3 by rfl] at this
      simpa [hz, pat4] using this
    have he0 := hε s
    have he1 := hε (s + 1)
    have he2 := hε (s + 2)
    have he3 := hε (s + 3)
    rcases he0 with ⟨hg, _⟩ | ⟨hg, he0'⟩
    · omega
    · rw [hg0] at he0'
      rw [ha0v] at he0'
      norm_num at he0'
      rcases he1 with ⟨hg, he1'⟩ | ⟨hg, _⟩
      · rw [ha1v] at he1'
        norm_num at he1'
        rcases he2 with ⟨hg, he2'⟩ | ⟨hg, _⟩
        · rw [ha2v] at he2'
          norm_num at he2'
          rcases he3 with ⟨hg, he3'⟩ | ⟨hg, _⟩
          · rw [ha3v] at he3'
            norm_num at he3'
            rw [he3', he2', he1', he0']
            ring
          · omega
        · omega
      · omega
  have hiter : ∀ m, ε (r + 4 * m) = (ε r - 36 * ((2 : ℚ) ^ m - 1)) / (2 : ℚ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show r + 4 * (m + 1) = r + 4 * m + 4 by omega]
        rw [hεstep m]
        rw [ih]
        field_simp
        ring
  obtain ⟨k, hk⟩ := hTdvd
  have hkpos : 0 < k := by omega
  have hfix : ε r = (ε r - 36 * ((2 : ℚ) ^ k - 1)) / (2 : ℚ) ^ k := by
    have h := hiter k
    have he : r + 4 * k = r + T := by omega
    rw [he] at h
    rw [hεper r] at h
    exact h
  have h36 : ε r = -36 := by
    have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [h2] at hfix
    have hsub : ε r * ((2 : ℚ) ^ k - 1) = -36 * ((2 : ℚ) ^ k - 1) := by linarith
    have h21 : (2 : ℚ) ^ k - 1 ≠ 0 := by
      have hlt : (1 : ℚ) < (2 : ℚ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    exact mul_left_injective₀ h21 hsub
  -- the excess at the other pattern positions
  have hεpat : ∀ m, ε (r + 4 * m + 2) = -25 ∧ ε (r + 4 * m) = -36 ∧
      ε (r + 4 * m + 1) = -21 ∧ ε (r + 4 * m + 3) = -30 := by
    intro m
    let s := r + 4 * m
    have hbase : ε s = -36 := by
      have := hiter m
      dsimp [s] at this ⊢
      rw [h36] at this
      have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp [h2] at this
      have hneg : 36 * (-1 - ((2 : ℚ) ^ m - 1)) = -36 * (2 : ℚ) ^ m := by ring
      rw [hneg] at this
      exact mul_left_injective₀ h2 this
    have hg0 : g s = 2 := by
      have := hgpat (4 * m)
      have hz : (4 * m) % 4 = 0 := by simpa using (Nat.mul_mod_right 4 m)
      simpa [s, hz] using this
    have hg1 : g (s + 1) = 1 := by
      have := hgpat (4 * m + 1)
      have hz : (4 * m + 1) % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 1) = s + 1 by rfl] at this
      simpa [hz] using this
    have hg2 : g (s + 2) = 1 := by
      have := hgpat (4 * m + 2)
      have hz : (4 * m + 2) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 2) = s + 2 by rfl] at this
      simpa [hz] using this
    have hg3 : g (s + 3) = 1 := by
      have := hgpat (4 * m + 3)
      have hz : (4 * m + 3) % 4 = 3 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 3) = s + 3 by rfl] at this
      simpa [hz] using this
    have ha0v : a s = 6 := by
      have := hfwd (4 * m)
      have hz : (4 * m) % 4 = 0 := by simpa using (Nat.mul_mod_right 4 m)
      simpa [s, hz, pat4] using this
    have ha1v : a (s + 1) = 3 := by
      have := hfwd (4 * m + 1)
      have hz : (4 * m + 1) % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 1) = s + 1 by rfl] at this
      simpa [hz, pat4] using this
    have ha2v : a (s + 2) = 4 := by
      have := hfwd (4 * m + 2)
      have hz : (4 * m + 2) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 2) = s + 2 by rfl] at this
      simpa [hz, pat4] using this
    have ha3v : a (s + 3) = 5 := by
      have := hfwd (4 * m + 3)
      have hz : (4 * m + 3) % 4 = 3 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [show r + (4 * m + 3) = s + 3 by rfl] at this
      simpa [hz, pat4] using this
    have he0 := hε s
    have he1 := hε (s + 1)
    have he2 := hε (s + 2)
    have he3 := hε (s + 3)
    rcases he0 with ⟨hg, _⟩ | ⟨hg, he0'⟩
    · omega
    · rw [hg0, ha0v] at he0'
      norm_num at he0'
      rcases he1 with ⟨hg, he1'⟩ | ⟨hg, _⟩
      · rw [ha1v] at he1'
        norm_num at he1'
        rcases he2 with ⟨hg, he2'⟩ | ⟨hg, _⟩
        · rw [ha2v] at he2'
          norm_num at he2'
          rcases he3 with ⟨hg, he3'⟩ | ⟨hg, _⟩
          · rw [ha3v] at he3'
            norm_num at he3'
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [he1', he0', hbase]
              norm_num
            · dsimp [s] at hbase ⊢
              exact hbase
            · rw [he0', hbase]
              norm_num
            · rw [he2', he1', he0', hbase]
              norm_num
          · omega
        · omega
      · omega
  -- the excess at the other pattern positions
  -- the data at class 0
  have h0data : (a 0 = 6 ∧ ε 0 = -36) ∨ (a 0 = 4 ∧ ε 0 = -25) := by
    by_cases hr0 : r = 0
    · left
      have ha0' : a 0 = 6 := by
        rw [hr0] at hr
        exact hr
      have hε0' : ε 0 = -36 := by
        rw [hr0] at h36
        exact h36
      exact ⟨ha0', hε0'⟩
    · have hreven : r % 2 = 0 := by
        have hc := hclass r
        have hg2 : g r = 2 := by
          have := hgpat 0
          have hz : 0 % 4 = 0 := by norm_num
          simpa [hz] using this
        rw [hg2] at hc
        have hdvd : 2 ∣ Nat.gcd T (r + 2) := by simpa using hc
        have : 2 ∣ r + 2 := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
        omega
      have hmod : (T - r) % 4 = 0 ∨ (T - r) % 4 = 2 := mod4_sub hrlt.le hT4 (mod4_even hreven)
      rcases hmod with h0m | h2m
      · left
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0m
        have ha0' : a 0 = a (r + 4 * q) := by
          have h := ha_per 0
          have he : r + 4 * q = T := by
            rw [← hq, Nat.add_comm]
            exact Nat.sub_add_cancel hrlt.le
          rw [← he] at h
          rw [show 0 + (r + 4 * q) = r + 4 * q by ac_rfl] at h
          exact h.symm
        refine ⟨?_, ?_⟩
        · rw [ha0']
          have := hfwd (4 * q)
          have hz : (4 * q) % 4 = 0 := by simpa using (Nat.mul_mod_right 4 q)
          simpa [hz, pat4] using this
        · have h := hεper 0
          have he : r + 4 * q = T := by
            rw [← hq, Nat.add_comm]
            exact Nat.sub_add_cancel hrlt.le
          rw [← he] at h
          rw [show 0 + (r + 4 * q) = r + 4 * q by ac_rfl] at h
          rw [h.symm]
          exact (hεpat q).2.1
      · right
        obtain ⟨q, hq⟩ : ∃ q, T - r = 4 * q + 2 := by
          refine ⟨(T - r) / 4, ?_⟩
          conv_lhs => rw [← Nat.mod_add_div (T - r) 4]
          rw [h2m]
          ac_rfl
        have ha0' : a 0 = a (r + 4 * q + 2) := by
          have h := ha_per 0
          have he : r + (4 * q + 2) = T := by
            rw [← hq, Nat.add_comm]
            exact Nat.sub_add_cancel hrlt.le
          rw [← he] at h
          rw [show 0 + (r + (4 * q + 2)) = r + 4 * q + 2 by ac_rfl] at h
          exact h.symm
        refine ⟨?_, ?_⟩
        · rw [ha0']
          have := hfwd (4 * q + 2)
          have hz : (4 * q + 2) % 4 = 2 := by
            rw [Nat.add_mod, Nat.mul_mod_right]
          rw [show r + (4 * q + 2) = r + 4 * q + 2 by ac_rfl] at this
          simpa [hz, pat4] using this
        · have h := hεper 0
          have he : r + (4 * q + 2) = T := by
            rw [← hq, Nat.add_comm]
            exact Nat.sub_add_cancel hrlt.le
          rw [← he] at h
          rw [show 0 + (r + (4 * q + 2)) = r + 4 * q + 2 by ac_rfl] at h
          rw [(hεpat q).1] at h
          exact h.symm
  -- the seed
  rcases h0data with ⟨ha06, hε06⟩ | ⟨ha04, hε04⟩
  · have hseed6 : (R : ℚ) * 6 + 12 + (-36 : ℚ) = (c : ℚ) * (R : ℚ) + (d : ℚ) := by
      rw [ha06, hε06] at hseed
      norm_num at hseed ⊢
      exact hseed
    have hR6 : R = 6 := seed_arith_M6_six c d hc hd hR hseed6
    refine ⟨0, hT, ?_⟩
    rw [ha06, hε06]
    have hRq : (R : ℚ) = 6 := by exact_mod_cast hR6
    rw [hRq]
    norm_num
  · have hseed4 : (R : ℚ) * 4 + 8 + (-25 : ℚ) = (c : ℚ) * (R : ℚ) + (d : ℚ) := by
      rw [ha04, hε04] at hseed
      norm_num at hseed ⊢
      exact hseed
    exfalso
    exact seed_arith_M6_four c d hc hd hR hseed4

/-! ## The full `d = 1` theorem -/

set_option maxHeartbeats 1000000 in
/-- **The `d = 1` case of (25.1).**  Every `d = 1` word (slopes in `[1,6]`,
class-allowed, four-step bound, periodic excess) with an integral seed solution
`R >= 4` has a proportional class: `R * a r + eps r = 0` for some `r < T`. -/
theorem d1_proportional_class {T : ℕ} (hT : 0 < T) {a g : ℕ → ℕ} {ε : ℕ → ℚ}
    (ha_per : ∀ r, a (r + T) = a r)
    (hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2))
    (hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
                  (1 < g r ∧ a r = a (r + 1) * g r))
    (h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1))
    (hpos : ∀ r, 1 ≤ a r)
    (ha6 : ∀ r, a r ≤ 6)
    (hε : ∀ r, (g r = 1 ∧ ε (r + 1) = ε r - 1 - (a r : ℚ)) ∨
               (1 < g r ∧ ε (r + 1) = (ε r - (a r : ℚ)) / (g r : ℚ)))
    (hεper : ∀ r, ε (r + T) = ε r)
    (R : ℤ) (c d : ℤ) (hc : c = 1 ∨ c = 2) (hd : d = 0 ∨ d = 2)
    (hR : (4 : ℤ) ≤ R)
    (hseed : (R : ℚ) * (a 0 : ℚ) + 2 * (a 0 : ℚ) + ε 0 = (c : ℚ) * (R : ℚ) + (d : ℚ)) :
    ∃ r, r < T ∧ (R : ℚ) * (a r : ℚ) + ε r = 0 := by
  by_cases h6 : ∃ r, a r = 6
  · exact d1_reset_M_6 hT ha_per hclass hstep h4 ha6 hε hεper h6 R c d hc hd hR hseed
  · have ha5 : ∀ r, a r ≤ 5 := by
      intro r
      have hle := ha6 r
      push_neg at h6
      have hne := h6 r
      omega
    exact d1_reset_M_le_5 hT ha_per hclass hstep h4 hpos ha5 hε hεper R c d hc hd hR hseed

end D1

namespace A262922


/-!
# The `d = 1` bridge: from the R2 four-seed data to the `d = 1` word theorem

Connects `D1.d1_proportional_class` (the complete `d = 1` case of (25.1)) to
R2's four-seed framework: a reset-free quasi-periodic tail whose slopes are
all integral (`T | s j`) and bounded by `6T` is impossible for `R >= 4`.
-/


open OMA.S_oeis_a262922


/-! ## No four consecutive coprime steps (copied from R1, which has them private) -/

set_option maxHeartbeats 1000000 in
private theorem bd_odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

set_option maxHeartbeats 1000000 in
private theorem bd_hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := bd_odd_before h0 (by omega)
  have hc := bd_odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

set_option maxHeartbeats 1000000 in
/-- No four consecutive coprime update steps: among any four consecutive
indices there are three consecutive ones starting at an even index. -/
theorem no_four_coprime (R u : ℕ) : ∀ n,
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1 ∧
       (sequence R u (n+3)).gcd (n+5) = 1) := by
  intro n h
  rcases h with ⟨h0, h1, h2, h3⟩
  by_cases hn : 2 ∣ n
  · exact bd_hit_even (R := R) (u := u) (n := n) hn ⟨h0, h1, h2⟩
  · exact bd_hit_even (R := R) (u := u) (n := n+1) (by omega) ⟨h1, h2, h3⟩

/-! ## Layer 1: the four-seed data with an integral slope word -/

set_option maxHeartbeats 1000000 in
/-- **The `d = 1` bridge at the word level.**  A four-seed pair `(v, s)` with
a `T`-periodic gcd word, integral slopes `T | s j` bounded by `6T`, forces a
proportional (reset) class, contradicting the periodicity of the gcd word. -/
theorem no_reset_free_d1_four_seeds {R T : ℕ} (hR : 4 ≤ R) (hT : 0 < T)
    (v s : ℕ → ℕ)
    (hseed : v 0 = R ∨ v 0 = R + 2 ∨ v 0 = 2 * R ∨ v 0 = 2 * R + 2)
    (hspos : ∀ j, 0 < s j) (hper : ∀ j, s (j + T) = s j)
    (hv : ∀ j, v (j + 1) = if (v j).gcd (j + 2) = 1 then v j + (j + 2) + R
        else v j / (v j).gcd (j + 2))
    (hs : ∀ j, if (v j).gcd (j + 2) = 1 then s (j + 1) = s j + T
        else s (j + 1) * (v j).gcd (j + 2) = s j)
    (hgw : ∀ j, (v (j + T)).gcd (j + T + 2) = (v j).gcd (j + 2))
    (hvper : ∀ j, v (j + T) = v j + s j)
    (hint : ∀ j, T ∣ s j) (hsle : ∀ j, s j ≤ 6 * T) : False := by
  let a : ℕ → ℕ := fun j => s j / T
  let g : ℕ → ℕ := fun j => (v j).gcd (j + 2)
  let ε : ℕ → ℚ := fun j => (v j : ℚ) - (a j : ℚ) * ((j + 2 : ℕ) : ℚ) - (R : ℚ) * (a j : ℚ)
  have hsT : ∀ j, s j = T * a j := by
    intro j
    dsimp [a]
    calc s j = s j / T * T := (Nat.div_mul_cancel (hint j)).symm
      _ = T * (s j / T) := Nat.mul_comm (s j / T) T
  have haT : ∀ j, a j * T = s j := by
    intro j
    dsimp [a]
    calc a j * T = s j / T * T := rfl
      _ = s j := Nat.div_mul_cancel (hint j)
  have hapos : ∀ r, 1 ≤ a r := by
    intro r
    have hs' : 0 < s r := hspos r
    have : 0 < T * a r := by rwa [← hsT r]
    exact Nat.succ_le_iff.mpr (Nat.pos_of_mul_pos_left this)
  have ha6 : ∀ r, a r ≤ 6 := by
    intro r
    have hle := hsle r
    rw [← haT r] at hle
    exact Nat.le_of_mul_le_mul_right hle hT
  have ha_per : ∀ r, a (r + T) = a r := by
    intro r
    dsimp [a]
    rw [hper r]
  have hstep : ∀ r, (g r = 1 ∧ a (r + 1) = a r + 1) ∨
      (1 < g r ∧ a r = a (r + 1) * g r) := by
    intro r
    by_cases hg1 : g r = 1
    · left
      refine ⟨hg1, ?_⟩
      have hsh := hs r
      rw [if_pos hg1] at hsh
      rw [hsT (r + 1), hsT r] at hsh
      have he : T * a (r + 1) = T * (a r + 1) := by
        rw [hsh]
        rw [Nat.mul_succ]
      exact Nat.eq_of_mul_eq_mul_left hT he
    · right
      have hgpos : 1 ≤ g r := by
        dsimp [g]
        exact Nat.succ_le_iff.mpr (Nat.gcd_pos_of_pos_right _ (by omega))
      have hg : 1 < g r := by omega
      refine ⟨hg, ?_⟩
      have hsh := hs r
      rw [if_neg hg1] at hsh
      rw [hsT (r + 1), hsT r] at hsh
      have he : T * (a (r + 1) * g r) = T * a r := by
        rw [← hsh]
        rw [Nat.mul_assoc]
      exact (Nat.eq_of_mul_eq_mul_left hT he).symm
  have hclass : ∀ r, g r = 1 ∨ g r ∣ Nat.gcd T (r + 2) := by
    intro r
    by_cases hg1 : g r = 1
    · exact Or.inl hg1
    · right
      have hd1 : g r ∣ r + 2 := by dsimp [g]; exact Nat.gcd_dvd_right _ _
      have hd2 : g r ∣ r + T + 2 := by
        have hg := hgw r
        dsimp [g] at hg ⊢
        rw [← hg]
        exact Nat.gcd_dvd_right _ _
      have hdT : g r ∣ T := by
        have hsub := Nat.dvd_sub hd2 hd1
        simpa using hsub
      exact Nat.dvd_gcd hdT hd1
  have hvseq : ∀ j, sequence R (v 0) j = v j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [OMA.S_oeis_a262922.sequence]
        rw [ih]
        exact (hv j).symm
  have h4 : ∀ r, ¬ (g r = 1 ∧ g (r + 1) = 1 ∧ g (r + 2) = 1 ∧ g (r + 3) = 1) := by
    intro r hconj
    rcases hconj with ⟨hg0, hg1, hg2, hg3⟩
    dsimp [g] at hg0 hg1 hg2 hg3
    have h4s := no_four_coprime R (v 0) r
    refine h4s ?_
    rw [hvseq r, hvseq (r + 1), hvseq (r + 2), hvseq (r + 3)]
    exact ⟨hg0, hg1, hg2, hg3⟩
  have hε : ∀ r, (g r = 1 ∧ ε (r + 1) = ε r - 1 - (a r : ℚ)) ∨
      (1 < g r ∧ ε (r + 1) = (ε r - (a r : ℚ)) / (g r : ℚ)) := by
    intro r
    by_cases hg1 : g r = 1
    · left
      refine ⟨hg1, ?_⟩
      have hvr := hv r
      rw [if_pos hg1] at hvr
      have hstepr := hstep r
      rcases hstepr with ⟨hg', ha⟩ | ⟨hg'', _⟩
      · dsimp [ε]
        rw [hvr, ha]
        push_cast
        ring
      · omega
    · right
      have hgpos : 1 ≤ g r := by
        dsimp [g]
        exact Nat.succ_le_iff.mpr (Nat.gcd_pos_of_pos_right _ (by omega))
      have hg : 1 < g r := by omega
      refine ⟨hg, ?_⟩
      have hvr := hv r
      rw [if_neg hg1] at hvr
      have hstepr := hstep r
      rcases hstepr with ⟨hg', _⟩ | ⟨hg'', ha⟩
      · omega
      · have hdiv : a r / g r = a (r + 1) := by
          rw [ha]
          exact Nat.mul_div_left (a (r + 1)) (by omega : 0 < g r)
        have hgne : (g r : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < g r))
        have hgdvdv : g r ∣ v r := by
          dsimp [g]
          exact Nat.gcd_dvd_left _ _
        have hmul : ε (r + 1) * (g r : ℚ) = ε r - (a r : ℚ) := by
          have hvrq : (v (r + 1) : ℚ) * (g r : ℚ) = (v r : ℚ) := by
            have hm : v (r + 1) * g r = v r := by
              rw [hvr]
              dsimp [g]
              exact Nat.div_mul_cancel hgdvdv
            exact_mod_cast hm
          have harq : (a (r + 1) : ℚ) * (g r : ℚ) = (a r : ℚ) := by
            exact_mod_cast ha.symm
          dsimp [ε, g]
          rw [← hvrq, ← harq]
          push_cast
          ring
        exact ((div_eq_iff hgne).mpr hmul.symm).symm
  have hεper : ∀ r, ε (r + T) = ε r := by
    intro r
    have hvper' := hvper r
    have haper' : a (r + T) = a r := ha_per r
    dsimp [ε]
    rw [hvper', haper', hsT r]
    rw [show r + T + 2 = (r + 2) + T by omega]
    push_cast
    ring
  -- the seed: v 0 = R * a 0 + 2 * a 0 + eps 0 ∈ {R, R+2, 2R, 2R+2}
  have hRz : (4 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  rcases hseed with h | h | h | h
  · obtain ⟨r, hrlt, hzero⟩ :=
      D1.d1_proportional_class hT ha_per hclass hstep h4 hapos ha6 hε hεper
        (R : ℤ) 1 0 (by norm_num) (by norm_num) hRz (by
          dsimp [ε]
          rw [h]
          norm_num
          ring)
    have hprop : v r = a r * (r + 2) := by
      have : (v r : ℚ) = (a r : ℚ) * (r + 2 : ℚ) := by
        have hεr : ε r = (v r : ℚ) - (a r : ℚ) * (r + 2 : ℚ) - (R : ℚ) * (a r : ℚ) := by
          dsimp [ε]
          norm_num
        rw [hεr] at hzero
        have hRc : (↑↑R : ℚ) = (↑R : ℚ) := by norm_num
        rw [hRc] at hzero
        norm_num at hzero ⊢
        linarith
      exact_mod_cast this
    have hgr : g r = r + 2 := by
      dsimp [g]
      rw [hprop]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hgrT : g (r + T) = r + T + 2 := by
      dsimp [g]
      rw [hvper r, hprop, hsT r]
      rw [show a r * (r + 2) + T * a r = a r * (r + T + 2) by
        rw [Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_comm T (a r)]
        rw [Nat.mul_add (a r) r T]
        ac_rfl]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hc := hgw r
    rw [← show g (r + T) = (v (r + T)).gcd (r + T + 2) by rfl] at hc
    rw [← show g r = (v r).gcd (r + 2) by rfl] at hc
    rw [hgr, hgrT] at hc
    omega
  · obtain ⟨r, hrlt, hzero⟩ :=
      D1.d1_proportional_class hT ha_per hclass hstep h4 hapos ha6 hε hεper
        (R : ℤ) 1 2 (by norm_num) (by norm_num) hRz (by
          dsimp [ε]
          rw [h]
          norm_num
          ring)
    have hprop : v r = a r * (r + 2) := by
      have : (v r : ℚ) = (a r : ℚ) * (r + 2 : ℚ) := by
        have hεr : ε r = (v r : ℚ) - (a r : ℚ) * (r + 2 : ℚ) - (R : ℚ) * (a r : ℚ) := by
          dsimp [ε]
          norm_num
        rw [hεr] at hzero
        have hRc : (↑↑R : ℚ) = (↑R : ℚ) := by norm_num
        rw [hRc] at hzero
        norm_num at hzero ⊢
        linarith
      exact_mod_cast this
    have hgr : g r = r + 2 := by
      dsimp [g]
      rw [hprop]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hgrT : g (r + T) = r + T + 2 := by
      dsimp [g]
      rw [hvper r, hprop, hsT r]
      rw [show a r * (r + 2) + T * a r = a r * (r + T + 2) by
        rw [Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_comm T (a r)]
        rw [Nat.mul_add (a r) r T]
        ac_rfl]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hc := hgw r
    rw [← show g (r + T) = (v (r + T)).gcd (r + T + 2) by rfl] at hc
    rw [← show g r = (v r).gcd (r + 2) by rfl] at hc
    rw [hgr, hgrT] at hc
    omega
  · obtain ⟨r, hrlt, hzero⟩ :=
      D1.d1_proportional_class hT ha_per hclass hstep h4 hapos ha6 hε hεper
        (R : ℤ) 2 0 (by norm_num) (by norm_num) hRz (by
          dsimp [ε]
          rw [h]
          norm_num
          ring)
    have hprop : v r = a r * (r + 2) := by
      have : (v r : ℚ) = (a r : ℚ) * (r + 2 : ℚ) := by
        have hεr : ε r = (v r : ℚ) - (a r : ℚ) * (r + 2 : ℚ) - (R : ℚ) * (a r : ℚ) := by
          dsimp [ε]
          norm_num
        rw [hεr] at hzero
        have hRc : (↑↑R : ℚ) = (↑R : ℚ) := by norm_num
        rw [hRc] at hzero
        norm_num at hzero ⊢
        linarith
      exact_mod_cast this
    have hgr : g r = r + 2 := by
      dsimp [g]
      rw [hprop]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hgrT : g (r + T) = r + T + 2 := by
      dsimp [g]
      rw [hvper r, hprop, hsT r]
      rw [show a r * (r + 2) + T * a r = a r * (r + T + 2) by
        rw [Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_comm T (a r)]
        rw [Nat.mul_add (a r) r T]
        ac_rfl]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hc := hgw r
    rw [← show g (r + T) = (v (r + T)).gcd (r + T + 2) by rfl] at hc
    rw [← show g r = (v r).gcd (r + 2) by rfl] at hc
    rw [hgr, hgrT] at hc
    omega
  · obtain ⟨r, hrlt, hzero⟩ :=
      D1.d1_proportional_class hT ha_per hclass hstep h4 hapos ha6 hε hεper
        (R : ℤ) 2 2 (by norm_num) (by norm_num) hRz (by
          dsimp [ε]
          rw [h]
          norm_num
          ring)
    have hprop : v r = a r * (r + 2) := by
      have : (v r : ℚ) = (a r : ℚ) * (r + 2 : ℚ) := by
        have hεr : ε r = (v r : ℚ) - (a r : ℚ) * (r + 2 : ℚ) - (R : ℚ) * (a r : ℚ) := by
          dsimp [ε]
          norm_num
        rw [hεr] at hzero
        have hRc : (↑↑R : ℚ) = (↑R : ℚ) := by norm_num
        rw [hRc] at hzero
        norm_num at hzero ⊢
        linarith
      exact_mod_cast this
    have hgr : g r = r + 2 := by
      dsimp [g]
      rw [hprop]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hgrT : g (r + T) = r + T + 2 := by
      dsimp [g]
      rw [hvper r, hprop, hsT r]
      rw [show a r * (r + 2) + T * a r = a r * (r + T + 2) by
        rw [Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_comm T (a r)]
        rw [Nat.mul_add (a r) r T]
        ac_rfl]
      exact Nat.gcd_eq_right ⟨a r, by rw [Nat.mul_comm]⟩
    have hc := hgw r
    rw [← show g (r + T) = (v (r + T)).gcd (r + T + 2) by rfl] at hc
    rw [← show g r = (v r).gcd (r + 2) by rfl] at hc
    rw [hgr, hgrT] at hc
    omega

set_option maxHeartbeats 1000000 in
private theorem bd_origin_seeds {R x y z : ℤ} (hR : 4 ≤ R) (hx : 0 < x.natAbs)
    (h0 : (x.natAbs = 1 ∧ y = x + R) ∨
      (x.natAbs ≠ 1 ∧ y * (x.natAbs : ℤ) = x))
    (h1 : z = y + 1 + R) :
    z = R ∨ z = R + 2 ∨ z = 2 * R ∨ z = 2 * R + 2 := by
  rcases Int.natAbs_eq x with h | h
  · rcases h0 with ⟨habs, hy⟩ | ⟨_, hy⟩
    · omega
    · have hy1 : y = 1 := by
        have he : (y - 1) * (x.natAbs : ℤ) = 0 := by linear_combination hy + h
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by omega))
      omega
  · rcases h0 with ⟨habs, hy⟩ | ⟨_, hy⟩
    · omega
    · have hy1 : y = -1 := by
        have he : (y - (-1)) * (x.natAbs : ℤ) = 0 := by linear_combination hy + h
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by omega))
      omega

/-! ## Layer 2: from the R1-style template data -/

set_option maxHeartbeats 1000000 in
/-- **The `d = 1` case of the reset-free branch.**  Template data (slopes
`d : ℕ → Fin (6T+1)`, periodic, affine, with the `+T`/halving dynamics) whose
slopes are all integral (`T | d n`, the `d = 1` subcase) cannot be all
positive: there is a reset class. -/
theorem d1_reset_free_from_data {R u T N : ℕ} (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (d : ℕ → Fin (6 * T + 1))
    (hperd : ∀ n, d (n + T) = d n)
    (haffd : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (hposd : ∀ n, 0 < (d n).val)
    (hintd : ∀ n, T ∣ (d n).val) : False := by
  let a := sequence R u
  have hqp : ∀ n ≥ N, a (n + 2 * T) + a n = 2 * a (n + T) := by
    intro n hn
    have h1 := haffd (n - N)
    have h2 := haffd (n - N + T)
    have hper' := hperd (n - N)
    have hn' : N + (n - N) = n := by omega
    rw [hn'] at h1
    have hnt : N + (n - N + T) = n + T := by omega
    rw [hnt] at h2
    rw [show n + T + T = n + 2 * T by omega] at h2
    rw [hper'] at h2
    dsimp [a] at h1 h2 ⊢
    rw [h1, h2]
    omega
  have hpos : ∀ n ≥ N, a n < a (n + T) := by
    intro n hn
    have h1 := haffd (n - N)
    have hp := hposd (n - N)
    have hn' : N + (n - N) = n := by omega
    rw [hn'] at h1
    dsimp [a] at h1 ⊢
    rw [h1]
    omega
  let K := N + 3
  let q := K * T - 2
  have hn : N + 3 ≤ K * T := Nat.le_mul_of_pos_right K hT
  have hq : q + 2 = K * T := by dsimp [q]; omega
  have hprefix (j : ℕ) : N ≤ q + j := by omega
  let s (j : ℕ) := a (q + j + T) - a (q + j)
  let v (j : ℕ) := (a (q + j) : ℤ) - (K : ℤ) * s j
  have hs (j : ℕ) : 0 < s j := Nat.sub_pos_of_lt (hpos (q + j) (hprefix j))
  have positive (z : ℕ) : 0 < a z := by
    induction z with
    | zero => exact hu
    | succ z ih =>
      change 0 < sequence R u (z + 1)
      rw [OMA.S_oeis_a262922.sequence]
      split
      · omega
      · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))
  have lane (j k : ℕ) : a (q + j + k * T) = a (q + j) + k * s j :=
    affine_of_second_differences hqp (hprefix j) k
  have transition (j : ℕ) :
      let g := (v j).gcd (j : ℤ)
      0 < g ∧
      ((g = 1 ∧ v (j + 1) = v j + j + R ∧ s (j + 1) = s j + T) ∨
       (g ≠ 1 ∧ v (j + 1) * g = v j ∧ s (j + 1) * g = s j)) := by
    apply affine_step_at_origin (a := a (q + j)) (c := a (q + (j + 1)))
      (b := s j) (d := s (j + 1)) (m := j) (T := T) (K := K) (R := R)
      (positive _) (hs (j + 1)) (by omega)
    intro k
    rw [← lane j k, ← lane (j + 1) k]
    rw [show q + (j + 1) + k * T = q + j + k * T + 1 by omega,
      show K * T + j + k * T = q + j + k * T + 2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  have v2 : v 2 = R ∨ v 2 = (R : ℤ) + 2 ∨ v 2 = 2 * (R : ℤ) ∨
      v 2 = 2 * (R : ℤ) + 2 := by
    have h0 := transition 0
    have h1 := transition 1
    simp only [Nat.cast_zero, Int.gcd_zero_right, add_zero] at h0
    simp only [Nat.cast_one, Int.gcd_one_right, ne_eq, not_true_eq_false, false_and,
      or_false] at h1
    exact bd_origin_seeds (by exact_mod_cast hR) h0.1
      (h0.2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)) h1.2.2.1
  have vpos (j : ℕ) : 0 < v (j + 2) := by
    induction j with
    | zero => simp only [Nat.zero_add]; omega
    | succ j ih =>
      have hz := transition (j + 2)
      have he : j + 1 + 2 = j + 2 + 1 := by omega
      rw [he]
      rcases hz.2 with ⟨_, hadd, _⟩ | ⟨_, hmul, _⟩
      · omega
      · by_contra! hle
        have hn := mul_nonpos_of_nonpos_of_nonneg hle
          (show (0 : ℤ) ≤ ↑((v (j + 2)).gcd (↑(j + 2))) by positivity)
        omega
  let vals (j : ℕ) := (v (j + 2)).toNat
  have vcast (j : ℕ) : (vals j : ℤ) = v (j + 2) := Int.toNat_of_nonneg (vpos j).le
  have hper (j : ℕ) : s (j + T) = s j := by
    have he := hqp (q + j) (hprefix j)
    change a (q + j + 2 * T) + a (q + j) = 2 * a (q + j + T) at he
    dsimp only [s]
    rw [show q + (j + T) + T = q + j + 2 * T by omega, ← Nat.add_assoc q j T]
    omega
  have hseed' : vals 0 = R ∨ vals 0 = R + 2 ∨ vals 0 = 2 * R ∨
      vals 0 = 2 * R + 2 := by
    have hv := vcast 0
    rcases v2 with he | he | he | he
    · exact Or.inl (by exact_mod_cast hv.trans he)
    · exact Or.inr (Or.inl (by exact_mod_cast hv.trans he))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast hv.trans he)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast hv.trans he)))
  have hv' : ∀ j, vals (j + 1) = if (vals j).gcd (j + 2) = 1 then
      vals j + (j + 2) + R else vals j / (vals j).gcd (j + 2) := by
    intro j
    have hz := transition (j + 2)
    rw [← vcast j, Int.gcd_natCast_natCast, show j + 2 + 1 = j + 1 + 2 by omega,
      ← vcast (j + 1)] at hz
    rcases hz.2 with ⟨hg, hv, _⟩ | ⟨hg, hv, _⟩
    · rw [if_pos hg]
      exact_mod_cast hv
    · rw [if_neg hg]
      have he : (vals j / (vals j).gcd (j + 2) : ℕ) * (vals j).gcd (j + 2) =
          vals j := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hcast : vals (j + 1) * (vals j).gcd (j + 2) = vals j := by exact_mod_cast hv
      exact Nat.eq_of_mul_eq_mul_right hz.1 (hcast.trans he.symm)
  have hs' : ∀ j, if (vals j).gcd (j + 2) = 1 then s (j + 1 + 2) = s (j + 2) + T
      else s (j + 1 + 2) * (vals j).gcd (j + 2) = s (j + 2) := by
    intro j
    have hz := transition (j + 2)
    rw [← vcast j, Int.gcd_natCast_natCast, show j + 2 + 1 = j + 1 + 2 by omega] at hz
    rcases hz.2 with ⟨hg, _, hd⟩ | ⟨hg, _, hd⟩
    · rwa [if_pos hg]
    · rwa [if_neg hg]
  have hper' : ∀ j, s (j + T + 2) = s (j + 2) := by
    intro j
    rw [show j + T + 2 = j + 2 + T by ac_rfl]
    exact hper (j + 2)
  have hvper' : ∀ j, vals (j + T) = vals j + s (j + 2) := by
    intro j
    have hz : (vals (j + T) : ℤ) = (vals j : ℤ) + s (j + 2) := by
      rw [vcast (j + T), vcast j]
      dsimp [v]
      rw [show j + T + 2 = j + 2 + T by ac_rfl]
      rw [hper (j + 2)]
      have h3 := lane (j + 2) 1
      rw [show q + (j + 2) + 1 * T = q + (j + 2 + T) by ac_rfl] at h3
      rw [h3]
      omega
    exact_mod_cast hz
  have hint' : ∀ j, T ∣ s (j + 2) := by
    intro j
    have h := haffd (q + j + 2 - N)
    have he : N + (q + j + 2 - N) = q + j + 2 := by omega
    rw [he] at h
    rw [show q + j + 2 + T = q + (j + 2) + T by ac_rfl] at h
    dsimp [s, a] at h ⊢
    rw [h]
    rw [show q + (j + 2) = q + j + 2 by ac_rfl]
    rw [Nat.add_sub_cancel_left]
    exact hintd (q + j + 2 - N)
  have hsle' : ∀ j, s (j + 2) ≤ 6 * T := by
    intro j
    have h := haffd (q + j + 2 - N)
    have he : N + (q + j + 2 - N) = q + j + 2 := by omega
    rw [he] at h
    rw [show q + j + 2 + T = q + (j + 2) + T by ac_rfl] at h
    dsimp [s, a] at h ⊢
    rw [h]
    rw [show q + (j + 2) = q + j + 2 by ac_rfl]
    rw [Nat.add_sub_cancel_left]
    exact Nat.le_of_lt_succ (d (q + j + 2 - N)).isLt
  have hgw' : ∀ j, (vals (j + T)).gcd (j + T + 2) = (vals j).gcd (j + 2) := by
    intro j
    let g (n : ℕ) := (vals n).gcd (n + 2)
    change g (j + T) = g j
    have step (i : ℕ) := hs' i
    change ∀ i, if g i = 1 then s (i + 1 + 2) = s (i + 2) + T
      else s (i + 1 + 2) * g i = s (i + 2) at step
    have pos (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_right _ (by omega)
    have he (i : ℕ) (h : g i ≠ 1) : s (i + 1 + 2) ≤ s (i + 2) := by
      have he := step i
      rw [if_neg h] at he
      rw [← he]
      exact Nat.le_mul_of_pos_right _ (pos i)
    have h0 := step j
    have h1 := step (j + T)
    have hshift : s (j + T + 1 + 2) = s (j + 1 + 2) := by
      rw [show j + T + 1 + 2 = j + 1 + 2 + T by ac_rfl]
      rw [hper (j + 1 + 2)]
    rw [hshift] at h1
    have hsidx : s (j + T + 2) = s (j + 2 + T) := by congr 1; ac_rfl
    rw [hsidx] at h1
    rw [hper (j + 2)] at h1
    by_cases e0 : g j = 1 <;> by_cases e1 : g (j + T) = 1
    · rw [e0, e1]
    · rw [if_pos e0] at h0
      have hh := he (j + T) e1
      rw [hshift] at hh
      rw [hsidx] at hh
      rw [hper (j + 2)] at hh
      omega
    · rw [if_pos e1] at h1
      have hh := he j e0
      omega
    · rw [if_neg e0] at h0
      rw [if_neg e1] at h1
      exact Nat.eq_of_mul_eq_mul_left (hs (j + 1 + 2)) (h1.trans h0.symm)
  exact no_reset_free_d1_four_seeds hR hT vals (fun j => s (j + 2)) hseed'
    (fun j => hs (j + 2)) hper' hv' hs' hgw' hvper' hint' hsle'

end A262922


/-!
# A262922: the non-integral period case of the reset-free branch

If a positive-slope affine tail of the sequence has a period `T` and some
period increment is not divisible by `T` (a "bad" increment, i.e. a rational
non-integral slope), then the tail admits a shorter positive affine period
`d < T`.  Strong induction on `T` therefore excludes every such tail, without
any hypothesis on the arithmetic of `T`.

The period descent is the one discovered by @yxchen-leo (PR #224529): a
deficient prime power `p^(e+1) | T` rescales the increments to `p`-units; five
translated progressions have integer numerators whose gcd with the index is
the original class divisor, only four seeds are possible at index one, and two
of the five translations coincide, producing the shorter period.
-/

namespace A262922

open OMA.S_oeis_a262922

/-! ## 1. The recurrence, positivity, and linear growth on a class -/

/-- One step of the recurrence. -/
def update (R x m : ℕ) : ℕ :=
  if x.gcd m = 1 then x + m + R else x / x.gcd m

theorem div_update {R x m : ℕ} (h : x.gcd m ≠ 1) :
    update R x m * x.gcd m = x := by
  simpa [update, h] using Nat.div_mul_cancel (Nat.gcd_dvd_left x m)

theorem positive_value (R initial : ℕ) (hi : 0 < initial) (n : ℕ) :
    0 < sequence R initial n := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    change 0 < update R (sequence R initial n) (n + 2)
    unfold update
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ih)

theorem line_of_second_difference (f : ℕ → ℕ)
    (h : ∀ k, f (k+2) + f k = 2*f (k+1)) (k : ℕ) :
    f k = f 0 + k * (f 1 - f 0) := by
  have step (j : ℕ) : f (j+1) + f 0 = f j + f 1 := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      change f (j+2) + f 0 = f (j+1) + f 1
      have := h j
      omega
  have balance (j : ℕ) : f j + j*f 0 = f 0 + j*f 1 := by
    induction j with
    | zero => simp
    | succ j ih => have := step j; simp only [Nat.succ_mul]; omega
  have ordered : f 0 ≤ f 1 := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (f 0 + 1) (show f 1 + 1 ≤ f 0 by omega)
    have := balance (f 0 + 1)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have eqv : f 1 = f 0 + (f 1 - f 0) := by omega
  have := balance k
  conv at this => rhs; rw [eqv, Nat.mul_add]
  omega

/-- An eventual affine tail: from `N` on, the sequence increases by a positive
period increment and the second difference with lag `T` vanishes. -/
def GrowingFrom (f : ℕ → ℕ) (T N : ℕ) : Prop :=
  ∀ n ≥ N, f n < f (n+T) ∧ f (n+2*T) + f n = 2 * f (n+T)

/-- The class increment of the tail, as a linear formula on the class. -/
theorem growing_line {f : ℕ → ℕ} {T N x : ℕ} (h : GrowingFrom f T N) (hx : N ≤ x) (k : ℕ) :
    f (x + k*T) = f x + k * (f (x+T) - f x) := by
  have h2 : ∀ j, f (x+(j+2)*T) + f (x+j*T) = 2*f (x+(j+1)*T) := by
    intro j
    have := (h (x+j*T) (by omega)).2
    rw [show x+j*T+2*T = x+(j+2)*T by ring,
        show x+j*T+T = x+(j+1)*T by ring] at this
    exact this
  have hl := line_of_second_difference (fun j => f (x+j*T)) h2 k
  simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm] using hl

/-! ## 2. One affine step on a whole progression -/

/-- Affine progressions of input and output values for one step. -/
structure AffStep (R T m a p b q : ℕ) : Prop where
  law : ∀ k, b + k*q = update R (a+k*p) (m+k*T)

private theorem gcd_constant {R T m a p b q : ℕ} (h : AffStep R T m a p b q)
    (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) (t : ℕ)
    (ht : (a+t*p).gcd (m+t*T) ≠ 1) :
    ∃ d, d ∣ T ∧ (∀ k, (a+k*p).gcd (m+k*T) = d) ∧ ∀ k, a+k*p = (b+k*q)*d := by
  let d := (a+t*p).gcd (m+t*T)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have htm : (b+t*q)*d = a+t*p := by rw [h.law t]; exact div_update ht
  let v := t + d * (p*b+q*a+1)
  have hc₁ : d ∣ a+v*p := by
    have hdiv := Nat.dvd_add (Nat.gcd_dvd_left (a+t*p) (m+t*T)) (dvd_mul_right d ((p*b+q*a+1)*p))
    dsimp [v]; convert hdiv using 1; ring
  have hc₂ : d ∣ m+v*T := by
    have hdiv := Nat.dvd_add (Nat.gcd_dvd_right (a+t*p) (m+t*T)) (dvd_mul_right d ((p*b+q*a+1)*T))
    dsimp [v]; convert hdiv using 1; ring
  have hgv : (a+v*p).gcd (m+v*T) ≠ 1 := by
    intro one
    have hdv := Nat.dvd_gcd hc₁ hc₂
    rw [one] at hdv
    exact ht (Nat.eq_one_of_dvd_one hdv)
  let y := b+v*q
  have hdvy : y ∣ a+v*p := by
    use (a+v*p).gcd (m+v*T)
    change a+v*p = (b+v*q)*_
    rw [h.law v]; exact (div_update hgv).symm
  have big : p*b+q*a < y := by
    have h1 := Nat.le_mul_of_pos_left (p*b+q*a+1) hd
    have h2 := Nat.le_mul_of_pos_right v hq
    dsimp [y, v] at *
    omega
  have he : q*(a+v*p) + p*b = p*y + q*a := by dsimp [y]; ring
  have hmod := congrArg (fun w => w % y) he
  have hz₁ : (q*(a+v*p)) % y = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvy q)
  change (q*(a+v*p)+p*b) % y = (p*y+q*a) % y at hmod
  rw [Nat.add_mod, hz₁, Nat.zero_add, Nat.mod_mod, Nat.mul_comm p y, Nat.mul_add_mod] at hmod
  rw [Nat.mod_eq_of_lt (by omega : p*b < y), Nat.mod_eq_of_lt (by omega : q*a < y)] at hmod
  have hp : p = q*d := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < b+t*q by omega)
    calc
      p*(b+t*q) = q*(a+t*p) := by nlinarith [hmod]
      _ = (q*d)*(b+t*q) := by rw [← htm]; ring
  have ha : a = b*d := by rw [hp] at htm; nlinarith [htm]
  have value (k : ℕ) : a+k*p = (b+k*q)*d := by rw [ha,hp]; ring
  have divisor (k : ℕ) : (a+k*p).gcd (m+k*T) = d := by
    have hne : (a+k*p).gcd (m+k*T) ≠ 1 := by
      intro hone
      have heq := h.law k
      rw [update, if_pos hone] at heq
      have hle := Nat.le_mul_of_pos_right (b+k*q) hd
      have hv := value k
      omega
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b+k*q by omega)
    rw [← value k, h.law k]
    exact div_update hne
  have d0 := Nat.gcd_dvd_right (a+0*p) (m+0*T)
  have d1 := Nat.gcd_dvd_right (a+1*p) (m+1*T)
  rw [divisor] at d0 d1
  simp only [zero_mul,one_mul,add_zero] at d0 d1
  exact ⟨d,(Nat.dvd_add_iff_right d0).mpr d1,divisor,value⟩

theorem branches {R T m a p b q : ℕ} (h : AffStep R T m a p b q)
    (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) :
    (∀ k, (a+k*p).gcd (m+k*T) = 1) ∨
    ∃ d, 1 < d ∧ d ∣ T ∧ (∀ k, (a+k*p).gcd (m+k*T) = d) ∧ ∀ k, a+k*p = (b+k*q)*d := by
  by_cases hall : ∀ k, (a+k*p).gcd (m+k*T) = 1
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    obtain ⟨d,hd,hg,hval⟩ := gcd_constant h hm hb hq t ht
    have hpos := Nat.gcd_pos_of_pos_right (a+t*p) (show 0 < m+t*T by omega)
    have he := hg t
    exact Or.inr ⟨d,by omega,hd,hg,hval⟩


/-! ## 3. The affine tail as data -/

/-- A growing affine tail of period `T` with base modulus `M`: the class
values and the period increments of the actual sequence. -/
structure Data (R T M : ℕ) where
  value : ℕ → ℕ
  inc : ℕ → ℕ
  value_pos : ∀ i, 0 < value i
  inc_pos : ∀ i, 0 < inc i
  per : ∀ i, inc (i+T) = inc i
  shift : ∀ i, value (i+T) = value i + inc i
  step : ∀ i, AffStep R T (M+i) (value i) (inc i) (value (i+1)) (inc (i+1))

/-- In a prime `p`, a linear progression hits every residue. -/
theorem hit_prime {p u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (a : ℕ) :
    ∃ k, p ∣ a+k*u := by
  let _ : Fact p.Prime := ⟨hp⟩
  let z := -(a:ZMod p)/(u:ZMod p)
  have hunit : (u:ZMod p) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff ..).mp h)
  use z.val
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [z]
  rw [div_mul_cancel₀ _ hunit,add_neg_cancel]


namespace Data

variable {R T M : ℕ}

/-- The fixed divisor of a class. -/
def factor (s : Data R T M) (i : ℕ) : ℕ := (s.value i).gcd (M+i)

/-- One class of the tail: either every member is coprime (an addition on the
whole class) or the divisor is a fixed `g > 1` and the class progresses by
dividing by `g`. -/
theorem move (s : Data R T M) (hm : 0 < M) (i : ℕ) :
    (s.inc (i+1) = s.inc i+T ∧ ∀ k, (s.value i+k*s.inc i).gcd (M+i+k*T) = 1) ∨
    ∃ g, 1 < g ∧ g ∣ T ∧ s.inc i = g*s.inc (i+1) ∧
      ∀ k, (s.value i+k*s.inc i).gcd (M+i+k*T) = g := by
  rcases branches (s.step i) (by omega) (s.value_pos _) (s.inc_pos _) with hall | ⟨g,hg,hT,hall,hval⟩
  · left
    refine ⟨?_,hall⟩
    have law (k : ℕ) : s.value (i+1)+k*s.inc (i+1)=s.value i+k*s.inc i+(M+i+k*T)+R := by
      rw [(s.step i).law,update,if_pos (hall k)]
    have h0 := law 0
    have h1 := law 1
    simp only [zero_mul,one_mul,add_zero] at h0 h1
    omega
  · right
    refine ⟨g,hg,hT,?_,hall⟩
    have h0 := hval 0
    have h1 := hval 1
    simp only [zero_mul,one_mul,add_zero] at h0 h1
    nlinarith [h0,h1]

theorem moves (s : Data R T M) (hm : 0 < M) (i : ℕ) :
    (∀ k, (s.value i+k*s.inc i).gcd (M+i+k*T) = s.factor i) ∧ s.factor i ∣ T ∧
    ((s.factor i = 1 ∧ s.value (i+1) = s.value i+(M+i)+R ∧ s.inc (i+1) = s.inc i+T) ∨
     (1 < s.factor i ∧ s.value i = s.factor i*s.value (i+1) ∧
      s.inc i = s.factor i*s.inc (i+1))) := by
  have h0 : s.value (i+1) = update R (s.value i) (M+i) := by simpa using (s.step i).law 0
  rcases s.move hm i with ⟨hu,hall⟩ | ⟨g,hg,hd,hu,hall⟩
  · have he : s.factor i = 1 := by simpa [factor] using hall 0
    have he' : (s.value i).gcd (M+i) = 1 := he
    exact ⟨he ▸ hall, he ▸ one_dvd _, Or.inl ⟨he, by simpa [update,he'] using h0, hu⟩⟩
  · have he : s.factor i = g := by simpa [factor] using hall 0
    refine ⟨he ▸ hall, he ▸ hd, Or.inr ⟨he ▸ hg, ?_, he ▸ hu⟩⟩
    have hh := div_update (R:=R) (x:=s.value i) (m:=M+i) (show (s.value i).gcd (M+i) ≠ 1 by
      change s.factor i ≠ 1; omega)
    rw [← h0] at hh
    rw [mul_comm]; exact hh.symm

/-- No division divisor is even, if twice the base modulus is even: the parity
of the values would have to be inconsistent. -/
theorem odd_factor_impossible (s : Data R T M) (hm : 0 < M)
    (hmT : T ∣ M) (heven : 2 ∣ M) (odd : ∀ i, ¬ 2 ∣ s.factor i) : False := by
  have inp (i : ℕ) (h : 2 ∣ M+i) : s.value i % 2 = 1 := by
    have hh : ¬ 2 ∣ s.value i := fun ha => odd i (Nat.dvd_gcd ha h)
    omega
  have pres (i : ℕ) (h : (M+i+R)%2=0) : s.value (i+1)%2=s.value i%2 := by
    rcases (s.moves hm i).2.2 with ⟨_,hv,_⟩ | ⟨_,hv,_⟩
    · omega
    · have hg : s.factor i%2=1 := by have := odd i; omega
      conv_rhs => rw [hv,Nat.mul_mod,hg,one_mul,Nat.mod_mod]
  have div_i (i : ℕ) : s.factor i ∣ i :=
    (Nat.dvd_add_iff_right (dvd_trans (s.moves hm i).2.1 hmT)).mpr (Nat.gcd_dvd_right ..)
  have g1 : s.factor 1=1 := Nat.dvd_one.mp (div_i 1)
  have g2 : s.factor 2=1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (div_i 2) with h|h
    · exact h
    · exact False.elim (odd 2 (by rw [h]))
  have v2 := inp 2 (by omega)
  by_cases hr : R%2=0
  · have v0 := inp 0 (by omega)
    have v1 := pres 0 (by omega)
    change s.value 1%2=s.value 0%2 at v1
    rcases (s.moves hm 1).2.2 with ⟨_,hv,_⟩ | ⟨hh,_⟩
    · change s.value 2=s.value 1+(M+1)+R at hv
      omega
    · omega
  · have v4 := inp 4 (by omega)
    have v3 := pres 3 (by omega)
    change s.value 4%2=s.value 3%2 at v3
    rcases (s.moves hm 2).2.2 with ⟨_,hv,_⟩ | ⟨hh,_⟩
    · change s.value 3=s.value 2+(M+2)+R at hv
      omega
    · omega

/-- The period increments are periodic. -/
theorem inc_periodic (s : Data R T M) (j k : ℕ) : s.inc (j+k*T) = s.inc j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,s.per,ih]

/-- Every prime dividing the period divides every period increment. -/
theorem prime_dvd (s : Data R T M) (hm : 0 < M)
    {p : ℕ} (hp : p.Prime) (hT : p ∣ T) (i : ℕ) : p ∣ s.inc i := by
  by_contra hn
  have prop (j : ℕ) (hj : ¬ p ∣ s.inc j) :
      (¬ p ∣ s.inc (j+1)) ∧ ∀ k, ¬ p ∣ (s.value j+k*s.inc j).gcd (M+j+k*T) := by
    rcases s.move hm j with ⟨h,hs⟩ | ⟨g,_,_,h,hs⟩
    · refine ⟨fun hnext => hj ((Nat.dvd_add_iff_left hT).mpr (h ▸ hnext)),?_⟩
      intro k; rw [hs]; exact hp.not_dvd_one
    · refine ⟨fun hnext => hj (h ▸ dvd_mul_of_dvd_right hnext g),?_⟩
      intro k; rw [hs]; exact fun hpg => hj (h ▸ dvd_mul_of_dvd_left hpg _)
  have stays (k : ℕ) : ¬ p ∣ s.inc (i+k) := by
    induction k with
    | zero => simpa using hn
    | succ k ih => exact (prop _ ih).1
  let k := (M+i)*(p-1)
  have align : M+(i+k)=(M+i)*p := by
    dsimp [k]
    have he : p-1+1=p := by have := hp.pos; omega
    conv => rhs; rw [←he,Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨l,hl⟩ := hit_prime hp (stays k) (s.value (i+k))
  have hm' : p ∣ M+(i+k)+l*T := by rw [align]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hT _)
  exact (prop _ (stays k)).2 l (Nat.dvd_gcd hl hm')

end Data


/-! ## 4. The deficient prime -/

/-- If some period increment is not divisible by the period, then there is a
prime `p >= 3` and an exponent `e >= 1` with `p^(e+1) | T`, `p^e` dividing
every increment exactly, and `p` dividing no class divisor. -/
theorem common_prime {R T M : ℕ} (s : Data R T M) (ht : 0 < T) (hm : 0 < M)
    (hmT : T ∣ M) (bad : ∃ i, ¬ T ∣ s.inc i) :
    ∃ p e, p.Prime ∧ 3 ≤ p ∧ 1 ≤ e ∧ p^(e+1) ∣ T ∧
      (∀ i, p^e ∣ s.inc i) ∧ (∀ i, ¬ p^(e+1) ∣ s.inc i) ∧ (∀ i, ¬ p ∣ s.factor i) := by
  classical
  let P (e : ℕ) := ∃ p i, Nat.Prime p ∧ p^(e+1) ∣ T ∧ ¬ p^(e+1) ∣ s.inc i
  have ex : ∃ e, P e := by
    obtain ⟨i,hi⟩ := bad
    have hh := mt (Nat.factorization_le_iff_dvd ht.ne' (s.inc_pos i).ne').mp hi
    change ¬ ∀ p, T.factorization p ≤ (s.inc i).factorization p at hh
    push Not at hh
    obtain ⟨p,hp⟩ := hh
    have pr : p.Prime := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_prime T h] at hp
      omega
    exact ⟨_,p,i,pr,(pr.pow_dvd_iff_le_factorization ht.ne').mpr hp,
      fun h => Nat.not_succ_le_self _ ((pr.pow_dvd_iff_le_factorization (s.inc_pos i).ne').mp h)⟩
  let e := Nat.find ex
  obtain ⟨p,i,pr,hT,hi⟩ : P e := Nat.find_spec ex
  have small (j : ℕ) : p^e ∣ s.inc j := by
    cases he : e with
    | zero => simp
    | succ v =>
      by_contra h
      exact (Nat.find_min ex (show v < e by omega)) ⟨p,j,pr, dvd_trans
        (pow_dvd_pow p (show v+1 ≤ e+1 by omega)) hT,h⟩
  have next (j : ℕ) (h : ¬ p^(e+1) ∣ s.inc j) : ¬ p^(e+1) ∣ s.inc (j+1) := by
    rcases (s.moves hm j).2.2 with ⟨_,_,hu⟩ | ⟨_,_,hu⟩
    · rw [hu]; exact fun hh => h ((Nat.dvd_add_iff_left hT).mpr hh)
    · exact fun hh => h (hu ▸ dvd_mul_of_dvd_right hh _)
  have future (k : ℕ) : ¬ p^(e+1) ∣ s.inc (i+k) := by
    induction k with
    | zero => simpa using hi
    | succ k ih => exact next _ ih
  have large (j : ℕ) : ¬ p^(e+1) ∣ s.inc j := by
    have hle := Nat.le_mul_of_pos_right i ht
    have h := future (j+i*T-i)
    rw [show i+(j+i*T-i)=j+i*T by omega, s.inc_periodic j i] at h
    exact h
  have unit (j : ℕ) : ¬ p ∣ s.factor j := by
    intro hd
    rcases (s.moves hm j).2.2 with ⟨h,_,_⟩ | ⟨_,_,hu⟩
    · exact pr.not_dvd_one (h ▸ hd)
    · apply large j
      rw [hu,pow_succ,mul_comm (p^e)]
      exact Nat.mul_dvd_mul hd (small _)
  have hpT : p ∣ T := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero e)) hT
  have he : 1 ≤ e := by
    by_contra! hz
    have z : e=0 := by omega
    exact large 0 (by simpa [z] using s.prime_dvd hm pr hpT 0)
  have h3 : 3 ≤ p := by
    have h2 := pr.two_le
    by_contra! hn
    have h : p=2 := by omega
    subst p
    exact s.odd_factor_impossible hm hmT (dvd_trans hpT hmT) unit
  exact ⟨p,e,pr,h3,he,hT,small,large,unit⟩

/-! ## 5. Translating progressions to modulus zero -/

theorem align {L d : ℕ} (hd : 0 < d) (cop : L.Coprime d) (c : ℕ) :
    ∃ k, d ∣ c+k*L := by
  let : NeZero d := ⟨hd.ne'⟩
  let z : ZMod d := -(c : ZMod d) * (L : ZMod d)⁻¹
  use z.val
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_assoc,mul_comm (L : ZMod d)⁻¹,ZMod.coe_mul_inv_eq_one L cop,mul_one,add_neg_cancel]

/-- Testing a common divisor on one genuine term of the progression realizes
the gcd of the extrapolated integer at the translated modulus, even at zero. -/
theorem transfer {a v c H i g p e : ℕ} (hp : p.Prime)
    (hc : ¬ p ∣ c) (hv : ¬ p ∣ v) (hg : ¬ p ∣ g) (gp : 0 < g)
    (allk : ∀ k, (a+k*(p^e*v)).gcd (i+(c+k*p^(e+1))*H)=g) :
    (↑p*(a:ℤ)-(c:ℤ)*v).natAbs.gcd i = g := by
  let y : ℤ := ↑p*(a:ℤ)-(c:ℤ)*v
  have py : ¬ p ∣ y.natAbs := by
    intro h
    have h1 := Int.natCast_dvd.mpr h
    have h2 : (p:ℤ) ∣ (p:ℤ)*a := dvd_mul_right _ _
    have h3 : (p:ℤ) ∣ (c:ℤ)*v := by
      rw [show (c:ℤ)*v=(p:ℤ)*a-y by dsimp [y]; ring]
      exact dvd_sub h2 h1
    have h4 : p ∣ c*v := by exact_mod_cast h3
    exact (hp.dvd_mul.mp h4).elim hc hv
  have test (d : ℕ) (hd : 0 < d) (pd : ¬ p ∣ d) :
      d ∣ g ↔ d ∣ y.natAbs.gcd i := by
    have co := hp.coprime_iff_not_dvd.mpr pd
    obtain ⟨k,hk⟩ := align hd (co.pow_left (e+1)) c
    let w := c+k*p^(e+1)
    let x := a+k*(p^e*v)
    have dw : d ∣ w := hk
    have hY : (↑p:ℤ)*x=y+(w:ℤ)*v := by dsimp [w,x,y]; rw [pow_succ]; ring
    have dwv : (d:ℤ) ∣ (w:ℤ)*v := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dw) _
    have cx : d ∣ x ↔ d ∣ y.natAbs := by
      rw [← Int.natCast_dvd]
      constructor
      · intro dx
        have dd : (d:ℤ) ∣ (p:ℤ)*x := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr dx) _
        rw [hY] at dd
        rw [show y=y+(w:ℤ)*v-(w:ℤ)*v by ring]
        exact dvd_sub dd dwv
      · intro dy
        have hh := dvd_add dy dwv
        rw [← hY] at hh
        apply co.symm.dvd_of_dvd_mul_left
        exact_mod_cast hh
    have cm : d ∣ i+w*H ↔ d ∣ i := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dw H)).symm
    rw [← allk k]
    change d ∣ x.gcd (i+w*H) ↔ _
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,cx,cm]
  have yz : 0 < y.natAbs := Nat.pos_of_ne_zero (fun h => py (h ▸ dvd_zero _))
  exact Nat.dvd_antisymm
    ((test _ (Nat.gcd_pos_of_pos_left _ yz) (fun h => py (dvd_trans h (Nat.gcd_dvd_left ..)))).mpr dvd_rfl)
    ((test _ gp hg).mp dvd_rfl)

/-- The abstract recurrence of a translated progression, at modulus `i`. -/
def Law (p R : ℕ) (y : ℕ → ℤ) : Prop := ∀ i,
  let g := (y i).natAbs.gcd i
  (g = 1 ∧ y (i+1)=y i+p*((i:ℤ)+R)) ∨ (1 < g ∧ y i=(g:ℤ)*y (i+1))

/-- The translated numerator at index `i`. -/
def numerator (a v : ℕ → ℕ) (p L H K j i : ℕ) : ℤ :=
  (p:ℤ)*a (i+j*H)-(K*L+j:ℕ)*v (i+j*H)

/-- Every translate `j` prime to `p` produces a sequence obeying the abstract
recurrence. -/
theorem translated {R T K p e H : ℕ} (s : Data R T (K*T)) (hm : 0 < K*T)
    (hp : p.Prime) (ht : T=p^(e+1)*H) {v : ℕ → ℕ}
    (scale : ∀ i, s.inc i=p^e*v i) (unit : ∀ i, ¬ p ∣ v i)
    (ug : ∀ i, ¬ p ∣ s.factor i) (j : ℕ) (hj : ¬ p ∣ j) :
    Law p R (numerator s.value v p (p^(e+1)) H K j) := by
  intro i
  let t := i+j*H
  let c := K*p^(e+1)+j
  have pc : ¬ p ∣ c := by
    have hd : p ∣ K*p^(e+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero e)) _
    exact fun h => hj ((Nat.dvd_add_iff_right hd).mpr h)
  have eqg := transfer (a:=s.value t) (H:=H) (i:=i) hp pc (unit t) (ug t)
    (Nat.gcd_pos_of_pos_left _ (s.value_pos t)) (e:=e) (by
      intro k
      rw [← scale,show i+(c+k*p^(e+1))*H=K*T+t+k*T by dsimp [t,c]; rw [ht]; ring]
      exact (s.moves hm t).1 k)
  change ( (numerator s.value v p (p^(e+1)) H K j i).natAbs.gcd i = 1 ∧ _) ∨
    (1 < (numerator s.value v p (p^(e+1)) H K j i).natAbs.gcd i ∧ _)
  change (numerator s.value v p (p^(e+1)) H K j i).natAbs.gcd i = s.factor t at eqg
  rw [eqg]
  have it : i+1+j*H=t+1 := by dsimp [t]; omega
  have hpos : 0 < p^e := pow_pos hp.pos _
  rcases (s.moves hm t).2.2 with ⟨one,ha,hu⟩ | ⟨big,ha,hu⟩
  · left
    refine ⟨one,?_⟩
    have hv : v (t+1)=v t+p*H := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← scale,hu,scale t,Nat.mul_add,ht,pow_succ]; ring
    simp only [numerator,it]
    change (p:ℤ)*s.value (t+1)-(c:ℕ)* (v (t+1):ℤ)=
      (p:ℤ)*s.value t-(c:ℕ)*(v t:ℤ)+p*((i:ℤ)+R)
    rw [ha,hv]
    have htz : (T:ℤ)=(p:ℤ)^(e+1)*H := by exact_mod_cast ht
    dsimp [t,c]; rw [htz,pow_succ]; ring
  · right
    refine ⟨big,?_⟩
    have hv : v t=s.factor t*v (t+1) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← scale,hu,scale (t+1)]; ring
    simp only [numerator,it]
    change (p:ℤ)*s.value t-(c:ℕ)*(v t:ℤ) =
      (s.factor t:ℤ)*((p:ℤ)*s.value (t+1)-(c:ℕ)*(v (t+1):ℤ))
    rw [ha,hv]; push_cast; ring

/-! ## 6. Only four seeds at index one, and collision of five translates -/

def seeds (p R : ℕ) : Finset ℤ := {-1,1,(p:ℤ)*R-1,(p:ℤ)*R+1}

theorem seed {p R : ℕ} {y : ℕ → ℤ} (h : Law p R y) : y 1 ∈ seeds p R := by
  have hh := h 0
  simp only [Nat.gcd_zero_right,Nat.cast_zero,zero_add] at hh
  simp only [seeds,Finset.mem_insert,Finset.mem_singleton]
  rcases Int.natAbs_eq (y 0) with pos|neg <;> rcases hh with ⟨hg,hy⟩ | ⟨hg,hy⟩
  · omega
  · have := mul_left_cancel₀ (a:=(↑(y 0).natAbs:ℤ)) (by omega)
        (b:=1) (c:=y 1) (by rw [mul_one,← hy]; omega)
    omega
  · omega
  · have := mul_left_cancel₀ (a:=(↑(y 0).natAbs:ℤ)) (by omega)
        (b:=-1) (c:=y 1) (by rw [mul_neg_one,← hy]; omega)
    omega

theorem deterministic {p R : ℕ} {x y : ℕ → ℤ}
    (hx : Law p R x) (hy : Law p R y) (eq : x 1=y 1) (k : ℕ) : x (1+k)=y (1+k) := by
  induction k with
  | zero => exact eq
  | succ k ih =>
    have a := hx (1+k)
    have b := hy (1+k)
    dsimp only at a b
    rw [ih] at a
    rcases a with ⟨hg,hv⟩ | ⟨hg,hv⟩ <;> rcases b with ⟨hg',hv'⟩ | ⟨hg',hv'⟩
    · exact hv.trans hv'.symm
    · omega
    · omega
    · exact mul_left_cancel₀ (by exact_mod_cast (show ((y (1+k)).natAbs.gcd (1+k)) ≠ 0 by omega)) (hv.symm.trans hv')

theorem collision {R p L : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (bound : p^2 ≤ L)
    (y : ℕ → ℕ → ℤ) (law : ∀ j, ¬ p ∣ j → Law p R (y j)) :
    ∃ j l, j < l ∧ l < L ∧ ∀ k, y j (1+k)=y l (1+k) := by
  let J : Finset ℕ := {1,2,p+1,p+2,2*p+1}
  have size : J.card=5 := by
    dsimp [J]
    repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)]
    rfl
  have member (j : ℕ) (h : j ∈ J) : ¬ p ∣ j ∧ j < L := by
    have h1 := hp.not_dvd_one
    have h2 : ¬ p ∣ 2 := fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
    have hl : 2*p+1 < L := by nlinarith [Nat.mul_le_mul_left p h3]
    have pp : p ∣ p := dvd_rfl
    have p2 : p ∣ 2*p := dvd_mul_left _ _
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h|h <;> subst j
    · exact ⟨h1,by omega⟩
    · exact ⟨h2,by omega⟩
    · exact ⟨fun hh => h1 ((Nat.dvd_add_iff_right pp).mpr hh),by omega⟩
    · exact ⟨fun hh => h2 ((Nat.dvd_add_iff_right pp).mpr hh),by omega⟩
    · exact ⟨fun hh => h1 ((Nat.dvd_add_iff_right p2).mpr hh),by omega⟩
  have hc : (seeds p R).card < J.card := by
    have hh : (seeds p R).card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨j,hj,l,hl,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun j => y j 1) (fun j hj => seed (law j (member j hj).1))
  have det := deterministic (law j (member j hj).1) (law l (member l hl).1) eq
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨j,l,h,(member l hl).2,det⟩
  · exact ⟨l,j,h,(member j hj).2,fun k => (det k).symm⟩


/-! ## 7. The period descent -/

/-- **Period descent.** A growing affine tail with a bad period increment has
a strictly shorter positive affine period, whose increment is again bad. -/
theorem shorten {R T K : ℕ} (s : Data R T (K*T)) (ht : 0 < T) (hm : 0 < K*T)
    (bad : ∃ i, ¬ T ∣ s.inc i) :
    ∃ r d, 0 < d ∧ d < T ∧
      (∀ k, s.value (r+k) < s.value (r+k+d) ∧
        s.value (r+k+2*d)+s.value (r+k)=2*s.value (r+k+d)) ∧
      ∃ k, ¬ d ∣ (s.value (r+k+d) - s.value (r+k)) := by
  obtain ⟨p,e,hp,h3,he,hT,small,large,ug⟩ := common_prime s ht hm (dvd_mul_left ..) bad
  obtain ⟨H,hT⟩ := hT
  have Hpos : 0 < H := by
    by_contra! h
    have hz : H=0 := by omega
    have hzero : T=0 := by simpa [hz] using hT
    omega
  let v (i : ℕ) := s.inc i / p^e
  have scale (i : ℕ) : s.inc i=p^e*v i := (Nat.mul_div_cancel' (small i)).symm
  have vu (i : ℕ) : ¬ p ∣ v i := fun h => large i (by rw [pow_succ,scale i]; exact Nat.mul_dvd_mul_left _ h)
  have vp (i : ℕ) : 0 < v i := Nat.pos_of_ne_zero (fun h => vu i (h ▸ dvd_zero _))
  let Y := numerator s.value v p (p^(e+1)) H K
  have law := translated s hm hp hT scale vu ug
  obtain ⟨j,l,jl,lL,eq⟩ := collision hp h3 (Nat.pow_le_pow_right hp.pos (show 2 ≤ e+1 by omega)) Y law
  have lift (j i : ℕ) : Y j (i+T)=Y j i+(p:ℤ)*s.inc (i+j*H) := by
    have ix : i+T+j*H=i+j*H+T := by omega
    have vper (z : ℕ) : v (z+T)=v z := by dsimp [v]; rw [s.per]
    dsimp only [Y,numerator]
    rw [ix,vper,s.shift]; push_cast; ring
  have same (k : ℕ) : s.inc (1+k+j*H)=s.inc (1+k+l*H) := by
    have hh := eq (k+T)
    rw [← Nat.add_assoc,lift,lift,eq k] at hh
    have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact_mod_cast (mul_left_cancel₀ hpz (add_left_cancel hh))
  have vsame (k : ℕ) : v (1+k+j*H)=v (1+k+l*H) := by dsimp [v]; rw [same]
  let d := (l-j)*H
  have jh : j*H+d=l*H := by dsimp [d]; rw [← Nat.add_mul]; congr 1; omega
  have dp : 0 < d := Nat.mul_pos (by omega) Hpos
  have dt : d < T := by
    calc d = (l-j)*H := rfl
         _ < p^(e+1)*H := Nat.mul_lt_mul_of_pos_right (by omega) Hpos
         _ = T := hT.symm
  let r := 1+j*H
  have rel (k : ℕ) : (p:ℤ)*(s.value (r+k+d):ℤ)-(p:ℤ)*s.value (r+k)=
      ((l:ℤ)-j)*v (r+k) := by
    have hh := eq k
    dsimp only [Y,numerator] at hh
    rw [← vsame] at hh
    have t1 : 1+k+j*H=r+k := by dsimp [r]; omega
    have t2 : 1+k+l*H=r+k+d := by dsimp [r]; omega
    rw [t1,t2] at hh
    push_cast at hh
    linarith only [hh]
  have mono (k : ℕ) : s.value (r+k) < s.value (r+k+d) := by
    have hh := rel k
    have jz : (j:ℤ)<l := by exact_mod_cast jl
    have hpos : 0 < ((l:ℤ)-j)*v (r+k) := mul_pos (sub_pos.mpr jz) (by exact_mod_cast vp _)
    have posp : (0:ℤ) < p := by exact_mod_cast hp.pos
    have hh' : (p:ℤ)*s.value (r+k) < p*s.value (r+k+d) := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_left hh' (le_of_lt posp))
  have aff (k : ℕ) : s.value (r+k+2*d)+s.value (r+k)=2*s.value (r+k+d) := by
    have h1 := rel k
    have h2 := rel (k+d)
    have veq := vsame k
    have ia : 1+k+j*H=r+k := by dsimp [r]; omega
    have ib : 1+k+l*H=r+(k+d) := by dsimp [r]; omega
    rw [ia,ib] at veq
    rw [← veq,show r+(k+d)+d=r+k+2*d by omega,show r+(k+d)=r+k+d by omega] at h2
    have hz : (p:ℤ)*((s.value (r+k+2*d):ℤ)+s.value (r+k))=p*(2*(s.value (r+k+d):ℤ)) := by
      linarith only [h1,h2]
    exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hz)
  have hdcast : (d:ℤ) = ((l:ℤ)-j)*H := by
    have h1 : ((l - j : ℕ) : ℤ) = (l:ℤ)-j := by omega
    dsimp [d]
    rw [h1]
  refine ⟨r,d,dp,dt,fun k => ⟨mono k, aff k⟩, ?_⟩
  -- a bad index for the shorter period
  obtain ⟨i0, hi0⟩ := bad
  let m0 := r/T + 1
  let k0 := i0 + m0*T - r
  have hlt : r < m0*T := by
    dsimp [m0]
    exact (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hk0 : r + k0 = i0 + m0*T := by dsimp [k0]; omega
  have hbadinc : ¬ T ∣ s.inc (r+k0) := by
    rw [hk0, s.inc_periodic i0 m0]
    exact hi0
  refine ⟨k0, ?_⟩
  intro hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hrel := rel k0
  have hD : ((s.value (r+k0+d):ℤ) - (s.value (r+k0):ℤ)) = (d:ℤ)*(m:ℤ) := by
    rw [← Nat.cast_sub (le_of_lt (mono k0)), hm]
    push_cast
    ring
  have hrel' : (p:ℤ) * ((s.value (r+k0+d):ℤ) - (s.value (r+k0):ℤ)) =
      ((l:ℤ)-j)*v (r+k0) := by
    have h := hrel
    ring_nf at h ⊢
    linarith only [h]
  rw [hD, hdcast] at hrel'
  have hlj : ((l:ℤ)-j) ≠ 0 := by
    have : (j:ℤ) < (l:ℤ) := by exact_mod_cast jl
    linarith
  have key : ((l:ℤ)-j) * ((p:ℤ)*H*(m:ℤ)) = ((l:ℤ)-j) * (v (r+k0):ℤ) := by
    calc ((l:ℤ)-j) * ((p:ℤ)*H*(m:ℤ)) = (p:ℤ) * (((l:ℤ)-j)*H*(m:ℤ)) := by ring
      _ = ((l:ℤ)-j)*v (r+k0) := hrel'
  have hv_eq : (v (r+k0):ℤ) = (p:ℤ)*H*(m:ℤ) := (mul_left_cancel₀ hlj key).symm
  have hv_nat : v (r+k0) = p*H*m := by
    have : ((v (r+k0) : ℕ) : ℤ) = ((p*H*m : ℕ) : ℤ) := by
      rw [hv_eq]; push_cast; ring
    exact_mod_cast this
  have : T ∣ s.inc (r+k0) := by
    rw [scale (r+k0), hT, hv_nat, pow_succ]
    exact ⟨m, by ring⟩
  exact hbadinc this

/-! ## 8. No growing tail with a bad increment -/

/-- There is no growing affine tail whose period does not divide some class
increment, for `R >= 4`. -/
theorem no_growing_bad (R initial : ℕ) (_hR : 4 ≤ R) (hi : 0 < initial) :
    ∀ T, 0 < T → ¬ ∃ N, GrowingFrom (sequence R initial) T N ∧
      ∃ n, N ≤ n ∧ ¬ T ∣ (sequence R initial (n+T) - sequence R initial n) := by
  intro T
  induction T using Nat.strong_induction_on with
  | h T ih =>
    intro ht
    rintro ⟨N, hgrow, n0, hn0, hbad0⟩
    let f := sequence R initial
    let K := N+3
    let b := K*T - 2
    have hbN : N ≤ b := by
      have h1 : N+3 ≤ (N+3)*T := Nat.le_mul_of_pos_right (N+3) ht
      dsimp [b, K]; omega
    have hb2 : b+2 = K*T := by
      have h2 : 3*1 ≤ K*T := Nat.mul_le_mul (by dsimp [K]; omega) ht
      dsimp [b]; omega
    let inc : ℕ → ℕ := fun i => f (b+i+T) - f (b+i)
    have hline : ∀ x, N ≤ x → ∀ k, f (x+k*T) = f x + k*(f (x+T)-f x) :=
      fun x hx k => growing_line hgrow hx k
    let s : Data R T (K*T) := {
      value := fun i => f (b+i)
      inc := inc
      value_pos := fun i => positive_value R initial hi _
      inc_pos := fun i => Nat.sub_pos_of_lt (hgrow (b+i) (by omega)).1
      per := fun i => by
        dsimp [inc]
        have h : f (b+i+2*T) + f (b+i) = 2*f (b+i+T) := (hgrow (b+i) (by omega)).2
        have hmono : f (b+i+T) < f (b+i+2*T) := by
          have := (hgrow (b+i+T) (by omega)).1
          simpa only [show b+i+T+T = b+i+2*T by ring] using this
        have e1 : b+(i+T)+T = b+i+2*T := by ring
        have e2 : b+(i+T) = b+i+T := by ring
        rw [e1, e2]
        omega
      shift := fun i => by
        dsimp [inc]
        have hmono : f (b+i) < f (b+i+T) := (hgrow (b+i) (by omega)).1
        have e2 : b+(i+T) = b+i+T := by ring
        rw [e2]
        omega
      step := fun i => ⟨fun k => by
        dsimp [inc]
        have h1 := hline (b+i) (by omega) k
        have h2 := hline (b+i+1) (by omega) k
        simp only [show b+(i+1) = b+i+1 by ring]
        have hrec : f (b+i+k*T+1) = update R (f (b+i+k*T)) (b+i+k*T+2) := by
          dsimp [f, update]
          rfl
        rw [← h2, ← h1]
        have e1 : b+i+1+k*T = b+i+k*T+1 := by ring
        have hK2 : 2 ≤ K*T := by
          have h2 : 3*1 ≤ K*T := Nat.mul_le_mul (by dsimp [K]; omega) ht
          omega
        have e2 : K*T+i+k*T = b+i+k*T+2 := by dsimp [b]; omega
        rw [e1, e2]
        exact hrec⟩ }
    have hbad : ∃ i, ¬ T ∣ s.inc i := by
      have hper : ∀ n m, N ≤ n → f (n+m*T+T) - f (n+m*T) = f (n+T) - f n := by
        intro n m hn
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep : f (n+(m+1)*T+T) - f (n+(m+1)*T) = f (n+m*T+T)-f (n+m*T) := by
            have h : f (n+m*T+2*T) + f (n+m*T) = 2*f (n+m*T+T) := (hgrow (n+m*T) (by omega)).2
            have hm1 : f (n+m*T) < f (n+m*T+T) := (hgrow (n+m*T) (by omega)).1
            have hm2 : f (n+m*T+T) < f (n+m*T+2*T) := by
              have := (hgrow (n+m*T+T) (by omega)).1
              simpa only [show n+m*T+T+T = n+m*T+2*T by ring] using this
            have e1 : n+(m+1)*T+T = n+m*T+2*T := by ring
            have e2 : n+(m+1)*T = n+m*T+T := by ring
            rw [e1, e2]
            omega
          rw [hstep, ih]
      let m := b/T + 1
      have hlt : b < m*T := by
        dsimp [m]
        exact (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
      have hbk : b + (n0 + m*T - b) = n0 + m*T := by omega
      refine ⟨n0 + m*T - b, ?_⟩
      dsimp [s, inc]
      rw [hbk]
      have hthis := hper n0 m hn0
      rw [hthis]
      exact hbad0
    obtain ⟨r, d, hdpos, hdlt, haff, hbadD⟩ := shorten s ht (by dsimp [K]; nlinarith) hbad
    have hgrow' : GrowingFrom f d (b+r) := by
      intro n hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      rw [hk]
      have h1 := (haff k).1
      have h2 := (haff k).2
      dsimp [s] at h1 h2
      constructor
      · have e1 : b+r+k = b+(r+k) := by ring
        have e2 : b+(r+k)+d = b+(r+k+d) := by ring
        rw [e1, e2]
        exact h1
      · have e1 : b+r+k = b+(r+k) := by ring
        have e2 : b+(r+k)+2*d = b+(r+k+2*d) := by ring
        have e3 : b+(r+k)+d = b+(r+k+d) := by ring
        rw [e1, e3, e2]
        exact h2
    have hbad2 : ∃ n, b+r ≤ n ∧ ¬ d ∣ (f (n+d) - f n) := by
      obtain ⟨k, hk⟩ := hbadD
      refine ⟨b+(r+k), by omega, ?_⟩
      dsimp [s] at hk
      rw [show b+(r+k)+d = b+(r+k+d) by ring, show b+(r+k) = b+(r+k) by ring]
      exact hk
    exact ih d hdlt hdpos ⟨b+r, hgrow', hbad2⟩


end A262922

open OMA.S_oeis_a262922

/-! ## The reset-free branch -/

/-- Hypothesis `H1` of the merged reduction `oeis-a262922.R1`. -/
theorem OMA.rootSolution_a262922_R1H1 : OMA.R_oeis_a262922_R1.H1 := by
  intro R u T N hR hu hT d hdat hpos
  obtain ⟨hper, haff, hstep, hex⟩ := hdat
  by_cases hint : ∀ n, T ∣ (d n).val
  · exact A262922.d1_reset_free_from_data hR hu hT d hper haff hpos hint
  · push Not at hint
    obtain ⟨n0, hn0⟩ := hint
    apply A262922.no_growing_bad R u hR hu T hT
    refine ⟨N, ?_, ?_⟩
    · intro n hn
      have h1 := haff (n-N)
      have h2 := haff (n-N+T)
      have h3 := hper (n-N)
      have e1 : N + (n-N) = n := by omega
      have e2 : N + (n-N+T) = n+T := by omega
      rw [e1] at h1
      rw [e2] at h2
      rw [show n+T+T = n+2*T by omega] at h2
      rw [h3] at h2
      have hp := hpos (n-N)
      constructor
      · omega
      · omega
    · refine ⟨N+n0, by omega, ?_⟩
      have h1 := haff n0
      have hp := hpos n0
      have he : sequence R u (N+n0+T) - sequence R u (N+n0) = (d n0).val := by omega
      rw [he]
      exact hn0

-- The step only adds premises to hypothesis H1 of reduction oeis-a262922.R1, proved above.
theorem OMA.solution : OMA.R_oeis_a262922_R1_H1_R1_H2_R1.H2 := by
  intro R u T N d hR hu hT _ hcore hpos _
  exact OMA.rootSolution_a262922_R1H1 R u T N hR hu hT d hcore hpos
