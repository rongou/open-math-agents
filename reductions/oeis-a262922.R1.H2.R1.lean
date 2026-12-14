import OMAReductions.R_oeis_a262922_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R1.H2.R1`

`R1.H2` is the last open hypothesis of the merged reduction `oeis-a262922.R1`
(`R1.H1` is proved on main), so proving `R1.H2` proves A262922.  This file
splits `R1.H2` at the **lane system** and settles one whole family of lanes.

## The lane system

From the data `(R, u, T, N, d)` of `R1.H2` put, for the lane `x` (a residue
class modulo `T`),

* value `A x = sequence R u (N+x)`, slope `B x = (d x).val`,
* modulus at the `k`-th representative `N+x+k*T` equal to `N+x+k*T+2`.

The affine relation gives `sequence R u (N+x+k*T) = A x + k*B x`, and the
trichotomy `affine_lane_gcd_or_reset` (reproduced here, from the merged `R3`
reduction, because a submission may import only its own reduction plus Mathlib)
says that every lane is of exactly one of three types:

* **add**    : `gcd = 1` for every `k`; then `B(x+1) = B x + T` and
  `A(x+1) = A x + (N+x+2) + R` (`lane_add`);
* **divide** : `gcd = g >= 2` for every `k`; then `g | B x` and
  `B(x+1) = B x / g` and `A(x+1) = A x / g` (`lane_div_step`), in particular a
  division never takes a positive slope to `0` (`lane_div_zero` is the
  slope-`0` case);
* **reset**  : `B x > 0`, `B(x+1) = 0` and `T * A x = B x * (N+x+2)`; this is
  the only way a slope can return to `0`.

## What is proved here

**Theorem (`no_add_only`).**  There is no solution of the lane system in which
every lane is an addition, a reset, or a division of slope `0` — equivalently,
in which no lane has a positive slope and a constant gcd `>= 2`.

Proof.  Take a lane `p` of slope `0` that adds.  It exists: if no lane of slope
`0` adds, then every lane of slope `0` divides, the slope stays `0` along the
whole cycle (`lane_div_zero`), so every lane has slope `0`, contradicting the
existence of a lane of slope `>= T`.

Then `p, p+1, ...` are additions with slopes `0, T, 2T, ...` up to the first
lane which is not an addition; that lane cannot be a division (its slope is
positive) so it is a reset, at lane `p+j` say, and the slope bound `B <= 6T`
forces `j <= 6`.  With the determinant `E x = T*A x - B x*(N+x+2)` the addition
step is `E(x+1) = E x + T*(R-1) - B x`, so the `j` additions from `p` give

    2*E(p+j) = 2*E(p) + 2*j*T*(R-1) - T*j*(j-1),

while the reset at `p+j` gives `E(p+j) = 0` and `E(p) = T*A p`.  Hence
`2*A p = j*(j+1-2*R)`; as `A p >= 1` and `j >= 1` this forces `j >= 2*R >= 8`,
contradicting `j <= 6`.

Two further structural lemmas are proved and used:

* `reset_of_pos_to_zero` — a slope leaves the positive values only at a reset
  (`lane_add` would make it `B + T`, `lane_div_step` keeps `B / g >= 1`);
* `exists_reset` — since a zero-slope lane and a lane of slope `>= T` both
  exist, some lane is a reset.  Hence the reset existence is *not* left to the
  hypotheses below (this also removes it from `H1`).

## Division-free excursions force `R <= 3`

`divide_free_excursion_R_le_three`: if `x₀` is a flat lane that adds, the lanes
`x₀+1, ..., x₀+n-1` add as well (so the excursion has no division before its reset), and lane
`x₀+n` is a reset, then `R <= 3`.  The value and slope at lane `x₀+j` are
`c + j*m + j*R + j*(j-1)/2` and `j*T`; the reset at `j = n` gives `c + n*R = n*(n+1)/2`; the
slope bound (`Fin (6*T+1)`) gives `n <= 6`; and `c >= 1` forces `R <= 3`.  Equivalently: for
`R >= 4` **every excursion contains a division**.

This is the sound half of the excursion accounting.  Note that it does *not* bound `R` in
general: with `A_w = sum_j (1_{[j add]} + alpha_j)L_j` and `W_w = sum_{j add} L_j` the exact
identity is `A_w = W_w + sum_j n_j` (with `alpha_j L_j = n_j`), so `R = 1 + (sum_j n_j - v)/W_w`
and a word with one addition and many divisions has `W_w = 1` while `sum_j n_j` grows with the
word length — the relaxed word problem is satisfiable for every `R`.  So the even-period leaves
cannot be closed by word combinatorics alone; they need the *forced* divisor arithmetic
(the divisor of a class is exactly `gcd(gcd(A,M), gcd(B,T))`, pinned by the state).

## Odd periods are impossible

`odd_period_impossible` (kernel-checked) proves that an odd period cannot occur at all:

* a zero-slope adding lane `x₀` has an odd value `c` (`exists_zero_slope_add` plus the gcd
  condition at `k = m`);
* its successor has slope `T` (odd), so by the parity invariant
  `not_two_dvd_det_of_odd_slope` its determinant `T*(c+R-1)` is odd; if that lane divided,
  the next lane would have odd slope `T/g` and an even determinant, contradiction — so it
  adds;
* then `x₀+2` has slope `2T` and an **even** value, so its divisor `d₂` is odd and
  `A₂/d₂` is even while `T/d₂` is odd: the criterion's two reduced progressions share a zero
  modulo `2` (`gcd_const_iff`), so its gcd is not constant; and it is not a reset
  (`A₂ = 2*M₂` would force `c + 2R = 3`).

## The remaining hypotheses

`main` decides between them by `by_cases` on "are there two distinct reset lanes?"; the
existence of a reset is proved in the file (`exists_reset`), and the parity of `T` is settled
(`odd_period_impossible`), so both leaves have an **even** period:

* **H1** — at most one reset lane (hence exactly one), **`T` even**;
* **H2** — at least two distinct reset lanes, **`T` even**.

Both carry the data of `R1.H2` plus the existence of a lane with positive slope and constant
gcd `>= 2`.
-/

namespace OMA.R_oeis_a262922_R1_H2_R1

open OMA.S_oeis_a262922

/-! ## Reproduced helpers (the merged `R1`/`R3` helpers are `private` there) -/

/-- Positivity of the sequence. -/
theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- An affine divisibility sequence is proportional. -/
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

/-- Two adjacent affine lanes either have a fixed gcd everywhere or the input
is proportional to the target time and the output is constant. -/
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
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ≥ M, g k ≠ 1 := by
    by_cases ha : ∃ i, g i = 1
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i + 1, fun k hk h => by have := add_unique i k hi h; omega⟩
    · exact ⟨0, fun k _ h => ha ⟨k, h⟩⟩
  by_cases hd : 0 < d
  · have hdet : d * a = b * c := affine_dvd_implies_proportional hd (N := M)
      (fun k hk => ⟨g k, divide k (hM k hk)⟩)
    have hgM := gpos M
    have hMne := hM M le_rfl
    have hMmul := divide M hMne
    have hcancel : (c + M * d) * (d * g M) = (c + M * d) * b := by
      linear_combination d * hMmul.symm + hdet
    have hfactor : d * g M = b := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    have hbase : a = c * g M := by
      rw [← hfactor] at hMmul
      nlinarith only [hMmul]
    left
    refine ⟨g M, fun k => ?_⟩
    have hx : a + k * b = (c + k * d) * g M := by rw [hbase, ← hfactor]; ring
    have hk : g k ≠ 1 := by
      intro hg
      have hr := hstep k
      change c + k * d = if g k = 1 then _ else _ at hr
      rw [if_pos hg] at hr
      have hle := Nat.le_mul_of_pos_right (c + k * d) hgM
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) ((divide k hk).symm.trans hx)
  · have hd0 : d = 0 := by omega
    by_cases hb : 0 < b
    · right
      refine ⟨hb, hd0, ?_⟩
      have hdiv (k : ℕ) (hk : M ≤ k) : a + k * b ∣ c * n + k * (c * T) := by
        have he := divide k (hM k hk)
        simp only [hd0, mul_zero, add_zero] at he
        rw [he, show c * n + k * (c * T) = c * (n + k * T) by ring]
        exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right _ _)
      have hz := affine_dvd_implies_proportional hb hdiv
      have hcancel : c * (T * a) = c * (b * n) := by linear_combination -hz
      exact Nat.eq_of_mul_eq_mul_left hc hcancel
    · have hb0 : b = 0 := by omega
      left
      refine ⟨g M, fun k => ?_⟩
      have hx : a = c * g M := by
        simpa [hb0, hd0] using divide M (hM M le_rfl)
      have hk : g k ≠ 1 := by
        intro hg
        have hr := hstep k
        change c + k * d = if g k = 1 then _ else _ at hr
        rw [if_pos hg, hb0, hd0] at hr
        have hle := Nat.le_mul_of_pos_right c (gpos M)
        omega
      have hh : a = c * g k := by simpa [hb0, hd0] using divide k hk
      exact Nat.eq_of_mul_eq_mul_left hc (hh.symm.trans hx)



/-! ## The lane system -/

variable {R u T N : ℕ}

/-- Periodic increments are periodic at multiples of the period. -/
theorem d_period {d : ℕ → ℕ} (hper : ∀ n, d (n+T) = d n) :
    ∀ n k : ℕ, d (n + k*T) = d n := by
  intro n k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]

/-- The affine value formula along a lane. -/
theorem affine {d : ℕ → Fin (6*T+1)}
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) :
    ∀ n k : ℕ, sequence R u (N + n + k*T) = sequence R u (N+n) + k*(d n).val := by
  intro n k
  induction k with
  | zero => simp
  | succ k ih =>
    have key : N + n + (k+1)*T = N + (n + k*T) + T := by ring
    rw [key, haff]
    simp only [← Nat.add_assoc]
    rw [ih, d_period (d := fun m => (d m).val) (fun m => by rw [hper]) n k]
    ring

/-- An addition lane: the slope grows by the period and the value by the
modulus plus `R`. -/
theorem lane_add {d : ℕ → Fin (6*T+1)}
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1) :
    (d (x+1)).val = (d x).val + T ∧
      sequence R u (N+x+1) = sequence R u (N+x) + (N+x+2) + R := by
  have key : ∀ k : ℕ, sequence R u (N+x+1) + k*(d (x+1)).val
      = sequence R u (N+x) + k*(d x).val + (N+x+k*T+2) + R := by
    intro k
    have hidx : N+x+k*T+1 = N+(x+1)+k*T := by ring
    have hE : sequence R u (N+x+k*T+1)
        = sequence R u (N+x) + k*(d x).val + (N+x+k*T+2) + R := by
      rw [OMA.S_oeis_a262922.sequence, if_pos (hx k),
        affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x k]
    have hF : sequence R u (N+x+k*T+1) = sequence R u (N+x+1) + k*(d (x+1)).val := by
      rw [hidx, affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x+1) k]
      simp only [← Nat.add_assoc]
    rw [← hF, hE]
  have e0 := key 0
  have e1 := key 1
  simp only [zero_mul, one_mul, Nat.add_zero] at e0 e1
  exact ⟨by omega, by omega⟩

/-- A division lane of slope `0` keeps the slope at `0`. -/
theorem lane_div_zero {d : ℕ → Fin (6*T+1)}
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g)
    (hb : (d x).val = 0) : (d (x+1)).val = 0 := by
  have key : ∀ k : ℕ, sequence R u (N+x+k*T+1) = sequence R u (N+x+k*T) / g := by
    intro k
    rw [OMA.S_oeis_a262922.sequence, if_neg (by rw [hx k]; omega), hx k]
  have F : ∀ k : ℕ, sequence R u (N+x+k*T+1) = sequence R u (N+x+1) + k*(d (x+1)).val := by
    intro k
    have hidx : N+x+k*T+1 = N+(x+1)+k*T := by ring
    rw [hidx, affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x+1) k]
    simp only [← Nat.add_assoc]
  have e0 := key 0
  have e1 := key 1
  have f1 := F 1
  simp only [zero_mul, one_mul, Nat.add_zero] at e0 e1 f1
  have g1 : sequence R u (N+x+T) = sequence R u (N+x) := by
    have h := affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x 1
    simpa [hb] using h
  rw [g1] at e1
  omega


/-- A division lane: the divisor divides the slope, and the slope is divided by
it. -/
theorem lane_div_step {d : ℕ → Fin (6*T+1)}
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) :
    g ∣ (d x).val ∧ (d (x+1)).val = (d x).val / g := by
  have hstep (k : ℕ) : sequence R u (N+x+k*T+1) = sequence R u (N+x+k*T) / g := by
    rw [OMA.S_oeis_a262922.sequence, if_neg (by rw [hx k]; omega), hx k]
  have hdvd0 : g ∣ sequence R u (N+x) := by
    have h := Nat.gcd_dvd_left (sequence R u (N+x+0*T)) (N+x+0*T+2)
    rw [hx 0] at h
    simpa using h
  have hdvd1 : g ∣ sequence R u (N+x) + (d x).val := by
    have h := Nat.gcd_dvd_left (sequence R u (N+x+1*T)) (N+x+1*T+2)
    rw [hx 1] at h
    have ha := affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x 1
    rw [ha] at h
    simpa using h
  have hb : g ∣ (d x).val := by
    obtain ⟨s, hs⟩ := hdvd0
    obtain ⟨t, ht⟩ := hdvd1
    refine ⟨t - s, ?_⟩
    have hle : s ≤ t := by
      have h1 : g * s ≤ g * t := by rw [← hs, ← ht]; omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    rw [Nat.mul_sub, ← hs, ← ht]
    omega
  have e0 : sequence R u (N+x+1) = sequence R u (N+x) / g := by simpa using hstep 0
  have e1 : sequence R u (N+x+T+1) = sequence R u (N+x+T) / g := by simpa using hstep 1
  have f1 : sequence R u (N+x+T) = sequence R u (N+x) + (d x).val := by
    simpa using affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x 1
  have g1 : sequence R u (N+x+T+1) = sequence R u (N+x+1) + (d (x+1)).val := by
    have h := affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x+1) 1
    simp only [one_mul] at h
    rw [show N + (x+1) + T = N+x+T+1 by ring, show N + (x+1) = N+x+1 by ring] at h
    exact h
  refine ⟨hb, ?_⟩
  have hsplit : (sequence R u (N+x) + (d x).val) / g
      = sequence R u (N+x) / g + (d x).val / g :=
    Nat.add_div_of_dvd_right hdvd0
  rw [g1, f1, hsplit] at e1
  omega

/-- A slope can leave the positive values only at a reset. -/
theorem reset_of_pos_to_zero {d : ℕ → Fin (6*T+1)}
    (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ}
    (htri : (∃ g, ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) ∨
      (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)))
    (hpos : 0 < (d x).val) (hz : (d (x+1)).val = 0) :
    0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2) := by
  rcases htri with ⟨g, hg⟩ | h
  · by_cases hg1 : g = 1
    · have ha := (lane_add hper haff (by intro k; rw [hg k, hg1])).1
      omega
    · have hg2 : 2 ≤ g := by
        have hp : 0 < (sequence R u (N+x+0*T)).gcd (N+x+0*T+2) := by
          have := Nat.gcd_pos_of_pos_left (N+x+0*T+2) (positive hu R (N+x))
          simpa using this
        rw [hg 0] at hp
        omega
      have hd := lane_div_step hper haff hg2 hg
      have hle : g ≤ (d x).val := Nat.le_of_dvd hpos hd.1
      have : 0 < (d (x+1)).val := by
        rw [hd.2]
        exact Nat.div_pos hle (by omega)
      omega
  · exact h

/-- Some slope is positive and some slope is zero, so some lane is a reset. -/
theorem exists_reset {d : ℕ → Fin (6*T+1)}
    (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (htri : ∀ x, (∃ g, ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) ∨
      (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)))
    (hzero : ∃ x, (d x).val = 0) (hhigh : ∃ x, T ≤ (d x).val) :
    ∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hzero
  obtain ⟨y, hy⟩ := hhigh
  -- a zero lane one period further
  have hperd : ∀ m k : ℕ, (d (m + k*T)).val = (d m).val :=
    d_period (d := fun m => (d m).val) (fun m => by rw [hper])
  have hex : ∃ j, (d (y+j)).val = 0 := by
    refine ⟨x₀ + (y/T + 1)*T - y, ?_⟩
    have hmod : y = y % T + y / T * T := by
      have h := Nat.mod_add_div y T
      rw [Nat.mul_comm T (y / T)] at h
      exact h.symm
    have hlt : y < (y / T + 1) * T := by
      have h1 : y % T < T := Nat.mod_lt y hT
      have h3 : (y / T + 1) * T = y / T * T + T := by ring
      omega
    have hge : y ≤ x₀ + (y/T + 1)*T := by omega
    have hy' : y + (x₀ + (y/T + 1)*T - y) = x₀ + (y/T + 1)*T := Nat.add_sub_of_le hge
    rw [hy', hperd x₀ (y/T + 1)]
    exact hx₀
  set j := Nat.find hex with hjdef
  have hj0 : (d (y+j)).val = 0 := by rw [hjdef]; exact Nat.find_spec hex
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · have h0 : (d y).val = 0 := by
        have hh := hj0
        rw [h] at hh
        simpa using hh
      omega
    · exact h
  have hjmin : ∀ i < j, (d (y+i)).val ≠ 0 := by
    intro i hi hzero'
    have h1 : Nat.find hex ≤ i := Nat.find_min' hex hzero'
    have h2 : i < Nat.find hex := by rw [← hjdef]; exact hi
    omega
  refine ⟨y + (j - 1), reset_of_pos_to_zero hu hper haff (htri (y + (j - 1))) ?_ ?_⟩
  · have h := hjmin (j - 1) (by omega)
    omega
  · have hidx : y + (j - 1) + 1 = y + j := by omega
    rw [hidx]
    exact hj0


/-- Some lane of slope `0` is an addition (otherwise every slope stays `0`). -/
theorem exists_zero_slope_add {d : ℕ → Fin (6*T+1)}
    (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (htri : ∀ x, (∃ g, ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) ∨
      (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)))
    (hzero : ∃ x, (d x).val = 0) (hhigh : ∃ x, T ≤ (d x).val) :
    ∃ x, (d x).val = 0 ∧ ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  -- a zero lane inside one period
  obtain ⟨n₀, hn₀⟩ := hzero
  have hz0 : ∃ x, x < T ∧ (d x).val = 0 := by
    refine ⟨n₀ % T, Nat.mod_lt n₀ hT, ?_⟩
    have hd := d_period (d := fun m => (d m).val) (fun m => by rw [hper]) (n₀ % T) (n₀ / T)
    have hcomm : n₀ % T + n₀ / T * T = n₀ := by
      rw [Nat.mul_comm]; exact Nat.mod_add_div n₀ T
    rw [hcomm] at hd
    rw [← hd]; exact hn₀
  obtain ⟨x₀, hx₀lt, hx₀⟩ := hz0
  -- every zero lane is a division lane
  have hdivg : ∀ x, (d x).val = 0 → ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g := by
    intro x hx
    rcases htri x with ⟨g, hg⟩ | hh
    · have hg1 : g ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := hcon x hx
        exact hk (by rw [hg k, h1])
      have hg2 : 2 ≤ g := by
        have hp : 0 < (sequence R u (N+x+0*T)).gcd (N+x+0*T+2) :=
          Nat.gcd_pos_of_pos_left _ (by simpa using positive hu R (N+x))
        rw [hg 0] at hp
        omega
      exact ⟨g, hg2, hg⟩
    · omega
  -- the slope stays zero all the way round
  have hall : ∀ k, (d (x₀ + k)).val = 0 := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      obtain ⟨g, hg, hgcd⟩ := hdivg (x₀ + k) ih
      exact lane_div_zero hper haff hg hgcd ih
  obtain ⟨y, hy⟩ := hhigh
  have hy0 : (d y).val = 0 := by
    by_cases hle : x₀ ≤ y
    · have hy' : y = x₀ + (y - x₀) := by omega
      rw [hy']; exact hall _
    · have hge : y < x₀ := by omega
      have hmod : x₀ < T := hx₀lt
      have hy' : y + T = x₀ + (y + T - x₀) := by omega
      have h1 : (d (y + T)).val = 0 := by
        rw [hy']
        exact hall _
      have h2 := d_period (d := fun m => (d m).val) (fun m => by rw [hper]) y 1
      rw [one_mul] at h2
      rw [← h2]; exact h1
  omega

/-!
## The exact fixed-divisor criterion (`H2-EXACT.md` Theorem 1)

Every search so far tested "the class gcd is constant" on a window of `k`.  The
next two lemmas replace that by the exact finite criterion.  For a lane whose
values are `A + k*B` and whose moduli are `M + k*T`, put

    d = gcd (gcd A M) (gcd B T)        (the "fixed divisor"),
    W = (T/d)*(A/d) - (B/d)*(M/d)      (an integer; for the lane's determinant
                                        `E = T*A - B*M` one has `E = d^2 * W`),

with the natural quotients (`d` divides all four numbers).

* `fixed_divisor_eq` (Theorem 1(a)): if the gcd is constant on the lane, it is `d`.
* `gcd_const_iff` (Theorem 1(b)): the gcd is constant (`= d`) **iff** no prime
  `p` of `W` has a `k` with `p | A/d + k*(B/d)` and `p | M/d + k*(T/d)`.

Proof of (b): `gcd (A+kB) (M+kT) = d * gcd (A/d + k*(B/d)) (M/d + k*(T/d))`
(`gcd_reduce`); a common prime divisor `p` of the two reduced terms divides
`(T/d)*(A/d + k*(B/d)) - (B/d)*(M/d + k*(T/d)) = W`, because the `k`-terms
cancel.  Conversely a prime of `W` dividing both reduced terms at some `k`
makes the reduced gcd exceed `1`.  No hypothesis on `W` is needed: the `W = 0`
case is the proportional lane, and the criterion correctly reports "not
constant" there.

`exists_common_zero_of_prime_dvd` is the finite-field step of the contrapositive
(given `p | W` and `p ∤ B/d`, choose `k = -(A/d)/(B/d) mod p`), and the
corollary `prime_dvd_reduced_slope_of_const` is the **practical form**: if a
prime `p | W` does *not* divide the reduced slope `B/d`, the class gcd is not
constant.  This is the tool for the next step (a non-constant class kills the
lane, hence the tail), and it replaces the window-of-`k` test used by every
earlier search with a check of the primes of one integer.
-/

/-! The exact fixed-divisor criterion for a lane (A262922, H2-EXACT Theorem 1). -/


/-- Theorem 1(a): if the gcd of `A + k*B` and `M + k*T` is constant, it is the
fixed divisor `gcd (gcd A M) (gcd B T)`. -/
theorem fixed_divisor_eq {A B M T g : ℕ}
    (h : ∀ k, (A + k*B).gcd (M + k*T) = g) :
    g = (A.gcd M).gcd (B.gcd T) := by
  have h0 := h 0
  have h1 := h 1
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
  have hA : g ∣ A := h0 ▸ Nat.gcd_dvd_left A M
  have hM : g ∣ M := h0 ▸ Nat.gcd_dvd_right A M
  have hAB : g ∣ A + B := h1 ▸ Nat.gcd_dvd_left (A+B) (M+T)
  have hMT : g ∣ M + T := h1 ▸ Nat.gcd_dvd_right (A+B) (M+T)
  have hB : g ∣ B := by
    have := Nat.dvd_sub hAB hA
    simpa using this
  have hT : g ∣ T := by
    have := Nat.dvd_sub hMT hM
    simpa using this
  have hgd : g ∣ (A.gcd M).gcd (B.gcd T) :=
    Nat.dvd_gcd (Nat.dvd_gcd hA hM) (Nat.dvd_gcd hB hT)
  have hdg : (A.gcd M).gcd (B.gcd T) ∣ g := by
    have h1 : (A.gcd M).gcd (B.gcd T) ∣ A.gcd M := Nat.gcd_dvd_left _ _
    have h2 : (A.gcd M).gcd (B.gcd T) ∣ A := h1.trans (Nat.gcd_dvd_left A M)
    have h3 : (A.gcd M).gcd (B.gcd T) ∣ M := h1.trans (Nat.gcd_dvd_right A M)
    rw [← h0]
    exact Nat.dvd_gcd h2 h3
  exact Nat.dvd_antisymm hgd hdg

/-- The fixed divisor divides all four data. -/
theorem dvd_of_fixed {A B M T : ℕ} :
    ((A.gcd M).gcd (B.gcd T)) ∣ A ∧ ((A.gcd M).gcd (B.gcd T)) ∣ M ∧
    ((A.gcd M).gcd (B.gcd T)) ∣ B ∧ ((A.gcd M).gcd (B.gcd T)) ∣ T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left A M)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right A M)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left B T)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right B T)

/-- The reduction of a lane to its fixed divisor. -/
theorem gcd_reduce {A B M T : ℕ} (k : ℕ) :
    (A + k*B).gcd (M + k*T)
      = ((A.gcd M).gcd (B.gcd T)) *
        ((A/((A.gcd M).gcd (B.gcd T)) + k*(B/((A.gcd M).gcd (B.gcd T)))).gcd
         (M/((A.gcd M).gcd (B.gcd T)) + k*(T/((A.gcd M).gcd (B.gcd T))))) := by
  obtain ⟨hA, hM, hB, hT⟩ := dvd_of_fixed (A:=A) (B:=B) (M:=M) (T:=T)
  have hA' : (A.gcd M).gcd (B.gcd T) * (A / ((A.gcd M).gcd (B.gcd T))) = A := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hA
  have hB' : (A.gcd M).gcd (B.gcd T) * (B / ((A.gcd M).gcd (B.gcd T))) = B := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hB
  have hM' : (A.gcd M).gcd (B.gcd T) * (M / ((A.gcd M).gcd (B.gcd T))) = M := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hM
  have hT' : (A.gcd M).gcd (B.gcd T) * (T / ((A.gcd M).gcd (B.gcd T))) = T := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hT
  have e1 : ((A.gcd M).gcd (B.gcd T)) * (A/((A.gcd M).gcd (B.gcd T))
      + k*(B/((A.gcd M).gcd (B.gcd T)))) = A + k*B := by
    calc ((A.gcd M).gcd (B.gcd T)) * (A/((A.gcd M).gcd (B.gcd T))
          + k*(B/((A.gcd M).gcd (B.gcd T))))
        = ((A.gcd M).gcd (B.gcd T)) * (A/((A.gcd M).gcd (B.gcd T)))
          + k * (((A.gcd M).gcd (B.gcd T)) * (B/((A.gcd M).gcd (B.gcd T)))) := by ring
      _ = A + k*B := by rw [hA', hB']
  have e2 : ((A.gcd M).gcd (B.gcd T)) * (M/((A.gcd M).gcd (B.gcd T))
      + k*(T/((A.gcd M).gcd (B.gcd T)))) = M + k*T := by
    calc ((A.gcd M).gcd (B.gcd T)) * (M/((A.gcd M).gcd (B.gcd T))
          + k*(T/((A.gcd M).gcd (B.gcd T))))
        = ((A.gcd M).gcd (B.gcd T)) * (M/((A.gcd M).gcd (B.gcd T)))
          + k * (((A.gcd M).gcd (B.gcd T)) * (T/((A.gcd M).gcd (B.gcd T)))) := by ring
      _ = M + k*T := by rw [hM', hT']
  rw [← e1, ← e2, Nat.gcd_mul_left]



/-- Theorem 1(b): the exact criterion.  With `d` the fixed divisor, the gcd is
constant (`= d`) exactly when no prime of `W = (T/d)*(A/d) - (B/d)*(M/d)` has a
common zero in the two reduced progressions `A/d + k*(B/d)` and
`M/d + k*(T/d)`. -/
theorem gcd_const_iff {A B M T : ℕ} (hT : 0 < T) :
    ((∀ k, (A + k*B).gcd (M + k*T) = (A.gcd M).gcd (B.gcd T)) ↔
      ∀ p : ℕ, p.Prime →
        (p : ℤ) ∣ ((T/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
            * ((A/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
          - ((B/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
            * ((M/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ) →
        ¬ ∃ k : ℕ, p ∣ (A/((A.gcd M).gcd (B.gcd T))
              + k*(B/((A.gcd M).gcd (B.gcd T))))
            ∧ p ∣ (M/((A.gcd M).gcd (B.gcd T))
              + k*(T/((A.gcd M).gcd (B.gcd T))))) := by
  set d := (A.gcd M).gcd (B.gcd T) with hdD
  obtain ⟨hA, hM, hB, hTd⟩ := dvd_of_fixed (A:=A) (B:=B) (M:=M) (T:=T)
  have hdpos : 0 < d := by
    rw [hdD]
    exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hT)
  set W : ℤ := ((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ) - ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ) with hW
  have key : ∀ (p k : ℕ), p ∣ (A/d + k*(B/d)) → p ∣ (M/d + k*(T/d)) → (p:ℤ) ∣ W := by
    intro p k hx hy
    have h1 : (p:ℤ) ∣ (((T/d) * (A/d + k*(B/d)) : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right hx (T/d)
    have h2 : (p:ℤ) ∣ (((B/d) * (M/d + k*(T/d)) : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right hy (B/d)
    have hsub : (p:ℤ) ∣ (((T/d) * (A/d + k*(B/d)) : ℕ) : ℤ)
        - (((B/d) * (M/d + k*(T/d)) : ℕ) : ℤ) := dvd_sub h1 h2
    have heq : (((T/d) * (A/d + k*(B/d)) : ℕ) : ℤ)
        - (((B/d) * (M/d + k*(T/d)) : ℕ) : ℤ) = W := by
      rw [hW]; push_cast; ring
    rw [heq] at hsub
    exact hsub
  constructor
  · intro hconst p hp hpW
    rintro ⟨k, hx, hy⟩
    have hpdvd : p ∣ (A/d + k*(B/d)).gcd (M/d + k*(T/d)) := Nat.dvd_gcd hx hy
    have hq : (A/d + k*(B/d)).gcd (M/d + k*(T/d)) ≠ 1 := by
      intro h1
      rw [h1] at hpdvd
      exact hp.not_dvd_one hpdvd
    have hred := gcd_reduce (A:=A) (B:=B) (M:=M) (T:=T) k
    rw [← hdD] at hred
    have hc := hconst k
    rw [hred] at hc
    have h1 : (A/d + k*(B/d)).gcd (M/d + k*(T/d)) = 1 := by
      have h2 : d * (A/d + k*(B/d)).gcd (M/d + k*(T/d)) = d * 1 := by rw [hc, Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left hdpos h2
    exact hq h1
  · intro hcrit k
    have hred := gcd_reduce (A:=A) (B:=B) (M:=M) (T:=T) k
    rw [← hdD] at hred
    rw [hred]
    have hq : (A/d + k*(B/d)).gcd (M/d + k*(T/d)) = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hx : p ∣ (A/d + k*(B/d)) := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hy : p ∣ (M/d + k*(T/d)) := hpdvd.trans (Nat.gcd_dvd_right _ _)
      exact hcrit p hp (key p k hx hy) ⟨k, hx, hy⟩
    rw [hq, Nat.mul_one]

/-- If a prime `p` divides `W = (T/d)*(A/d) - (B/d)*(M/d)` but not `B/d`, then
the two reduced progressions share a zero modulo `p`. -/
theorem exists_common_zero_of_prime_dvd {A B M T : ℕ} {d : ℕ}
    {p : ℕ} (hp : p.Prime)
    (hy : ¬ p ∣ B/d)
    (hpW : (p : ℤ) ∣ ((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ) - ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ)) :
    ∃ k : ℕ, p ∣ (A/d + k*(B/d)) ∧ p ∣ (M/d + k*(T/d)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  -- vanishing of W in ZMod p
  have hW0 : ((T/d : ℕ) : ZMod p) * ((A/d : ℕ) : ZMod p)
      - ((B/d : ℕ) : ZMod p) * ((M/d : ℕ) : ZMod p) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ)
      - ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ))) p).mpr hpW
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast] at h
    exact h
  -- the reduced slope is a unit
  have hyne : ((B/d : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    apply hy
    have h1 : (((B/d : ℕ) : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast]; exact hz
    have h2 : (p : ℤ) ∣ ((B/d : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
    exact_mod_cast h2
  -- k := -x/y
  set kk : ZMod p := -(((A/d : ℕ) : ZMod p)) * (((B/d : ℕ) : ZMod p))⁻¹ with hkk
  have hx : ((A/d : ℕ) : ZMod p) + kk * ((B/d : ℕ) : ZMod p) = 0 := by
    have hy' : ((B/d : ℕ) : ZMod p) * (((B/d : ℕ) : ZMod p))⁻¹ = 1 :=
      mul_inv_cancel₀ hyne
    rw [hkk]
    linear_combination (-(((A/d : ℕ) : ZMod p))) * hy'
  have hu : ((M/d : ℕ) : ZMod p) + kk * ((T/d : ℕ) : ZMod p) = 0 := by
    have hdet : ((T/d : ℕ) : ZMod p) * ((A/d : ℕ) : ZMod p)
        = ((B/d : ℕ) : ZMod p) * ((M/d : ℕ) : ZMod p) := by linear_combination hW0
    have hy' : ((B/d : ℕ) : ZMod p) * (((B/d : ℕ) : ZMod p))⁻¹ = 1 :=
      mul_inv_cancel₀ hyne
    rw [hkk]
    linear_combination (-(((B/d : ℕ) : ZMod p))⁻¹) * hdet + (-(((M/d : ℕ) : ZMod p))) * hy'
  refine ⟨kk.val, ?_, ?_⟩
  · have hk : ((kk.val : ℕ) : ZMod p) = kk := ZMod.natCast_zmod_val kk
    have h : (((A/d + kk.val*(B/d) : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast]
      push_cast
      rw [hk]
      exact hx
    have h2 : (p : ℤ) ∣ ((A/d + kk.val*(B/d) : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    exact_mod_cast h2
  · have hk : ((kk.val : ℕ) : ZMod p) = kk := ZMod.natCast_zmod_val kk
    have h : (((M/d + kk.val*(T/d) : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast]
      push_cast
      rw [hk]
      exact hu
    have h2 : (p : ℤ) ∣ ((M/d + kk.val*(T/d) : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    exact_mod_cast h2

/-- **Corollary of the criterion.**  A constant class gcd forces every prime of
`W` to divide the reduced slope `B/d`.  Contrapositively: a prime `p | W` with
`p ∤ B/d` witnesses that the class gcd is *not* constant (this is the form in
which the criterion is used to kill a lane). -/
theorem prime_dvd_reduced_slope_of_const {A B M T : ℕ} (hT : 0 < T)
    (hconst : ∀ k, (A + k*B).gcd (M + k*T) = (A.gcd M).gcd (B.gcd T))
    {p : ℕ} (hp : p.Prime)
    (hpW : (p : ℤ) ∣ ((T/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
            * ((A/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
          - ((B/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
            * ((M/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)) :
    p ∣ B / ((A.gcd M).gcd (B.gcd T)) := by
  by_contra hy
  obtain ⟨k, hx, hky⟩ := exists_common_zero_of_prime_dvd (d := (A.gcd M).gcd (B.gcd T)) hp hy hpW
  exact ((gcd_const_iff hT).mp hconst p hp hpW) ⟨k, hx, hky⟩


/-- An odd divisor of an even product forces the cofactor to be even. -/
theorem two_dvd_of_dvd_mul_odd {dd X : ℕ} (hdd : ¬ 2 ∣ dd) (h : 2 ∣ dd * X) : 2 ∣ X := by
  have h1 : dd % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one dd with h' | h'
    · exact absurd (Nat.dvd_of_mod_eq_zero h') hdd
    · exact h'
  have h2 : (dd * X) % 2 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod, h1, Nat.one_mul] at h2
  have h3 : X % 2 % 2 = X % 2 := Nat.mod_eq_of_lt (Nat.mod_lt X (by norm_num))
  rw [h3] at h2
  exact Nat.dvd_of_mod_eq_zero h2

/-- **Odd periods force odd `R`.**  In an affine tail with a zero-slope lane and `R >= 4`,
an odd period forces `R` odd; equivalently, for even `R` the period is even.

Proof.  Some zero-slope lane adds (`exists_zero_slope_add`); its value `c` is odd, because the
gcd condition at `k = N+x+2` sees the even modulus `m*(1+T)` (`T` odd).  The successor lane has
slope `T` (odd), value `A = c + m + R` and modulus `M = m+1`; it is not a reset (`T*A = T*M`
would give `c + R = 1`), so its gcd is constant, and the corollary of the exact criterion
(`prime_dvd_reduced_slope_of_const`, with `p = 2`) says `2` cannot divide the reduced
determinant `W`, because `2` does not divide the reduced slope `T/d`.  If `R` were even then
`A - M = c + R - 1` would be even, hence `A/d - M/d` even (`d` odd), hence `2 | W`. -/
theorem odd_period_odd_R {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}
    (hR : 4 ≤ R) (hT : 0 < T) (hu : 0 < u) (hodd : Odd T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (htri : ∀ x, (∃ g, ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) ∨
      (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)))
    (hzero : ∃ x, (d x).val = 0) (hhigh : ∃ x, T ≤ (d x).val) :
    Odd R := by
  classical
  obtain ⟨x₀, hx₀, hx₀add⟩ := exists_zero_slope_add hT hu hper haff htri hzero hhigh
  set c := sequence R u (N+x₀) with hc
  set m := N + x₀ + 2 with hm
  -- (1) the flat value is odd
  have hcodd : Odd c := by
    have h1 := hx₀add m
    have haff' : sequence R u (N+x₀+m*T) = c := by
      rw [affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x₀ m, hx₀, hc,
        Nat.mul_zero, Nat.add_zero]
    rw [haff'] at h1
    have hidx : N + x₀ + m*T + 2 = m * (1 + T) := by rw [hm]; ring
    rw [hidx] at h1
    obtain ⟨s, hs⟩ := hodd
    have h2m : 2 ∣ m * (1 + T) := by
      rw [Nat.add_comm 1 T]
      exact dvd_mul_of_dvd_right ⟨s + 1, by rw [hs]; ring⟩ m
    rcases Nat.even_or_odd c with he | ho
    · exfalso
      rw [even_iff_two_dvd] at he
      have h2 : 2 ∣ c.gcd (m * (1 + T)) := Nat.dvd_gcd he h2m
      rw [h1] at h2
      exact absurd h2 (by norm_num)
    · exact ho
  -- (2) the successor lane
  have hb1 : (d (x₀+1)).val = T := by
    have h := (lane_add hper haff hx₀add).1
    rw [hx₀] at h
    omega
  have ha1 : sequence R u (N+x₀+1) = c + m + R := by
    have h := (lane_add hper haff hx₀add).2
    rw [← hc, ← hm] at h
    exact h
  have hnotres : ¬ (0 < (d (x₀+1)).val ∧ (d (x₀+2)).val = 0 ∧
      T * sequence R u (N+x₀+1) = (d (x₀+1)).val * (N+x₀+1+2)) := by
    rintro ⟨-, -, heq⟩
    rw [ha1, hb1] at heq
    have hidx : N+x₀+1+2 = m + 1 := by omega
    rw [hidx] at heq
    have h2 : c + m + R = m + 1 := Nat.eq_of_mul_eq_mul_left hT heq
    omega
  -- (3) its gcd is constant
  set A := sequence R u (N+x₀+1) with hA
  set M := N+x₀+1+2 with hM
  have hg : ∃ g, ∀ k, (A + k*T).gcd (M + k*T) = g := by
    rcases htri (x₀+1) with ⟨g, hg⟩ | hh
    · refine ⟨g, fun k => ?_⟩
      have ha : sequence R u (N+(x₀+1)+k*T) = A + k*T := by
        have h0 := affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x₀+1) k
        rw [h0, hb1]
        have hN : N + (x₀+1) = N + x₀ + 1 := by omega
        rw [hN, hA]
      have hm2 : N+(x₀+1)+k*T+2 = M + k*T := by rw [hM]; ring
      have hk := hg k
      rwa [ha, hm2] at hk
    · exact absurd hh hnotres
  have hconst : ∀ k, (A + k*T).gcd (M + k*T) = (A.gcd M).gcd (T.gcd T) := by
    intro k
    obtain ⟨g, hgk⟩ := hg
    rw [← fixed_divisor_eq hgk]
    exact hgk k
  -- (4) `2` does not divide the reduced determinant
  set dd := (A.gcd M).gcd (T.gcd T) with hdd
  have hddT : dd ∣ T := by
    rw [hdd]; exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have h2W : ¬ (2:ℤ) ∣ ((T/dd : ℕ) : ℤ) * ((A/dd : ℕ) : ℤ)
      - ((T/dd : ℕ) : ℤ) * ((M/dd : ℕ) : ℤ) := by
    intro hdvd
    have h2B : 2 ∣ T / dd := by
      have h := prime_dvd_reduced_slope_of_const (A:=A) (B:=T) (M:=M) (T:=T) hT hconst
        Nat.prime_two (by rw [← hdd]; exact hdvd)
      rwa [← hdd] at h
    have hdivdvd : T / dd ∣ T := ⟨dd, (Nat.div_mul_cancel hddT).symm⟩
    have h2T : 2 ∣ T := h2B.trans hdivdvd
    rw [← even_iff_two_dvd] at h2T
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := h2T
    omega
  -- (5) if `R` were even then `2` would divide it
  rcases Nat.even_or_odd R with hRe | hRo
  · exfalso
    have hAM : A - M = c + R - 1 := by rw [ha1, hM, hm]; omega
    have hMeA : M ≤ A := by rw [ha1, hM, hm]; omega
    have h2AM : 2 ∣ A - M := by
      rw [hAM]
      obtain ⟨s, hs⟩ := hcodd
      obtain ⟨t, ht⟩ := hRe
      exact ⟨s + t, by omega⟩
    have hddA : dd ∣ A := by
      rw [hdd]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hddM : dd ∣ M := by
      rw [hdd]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hddodd : ¬ 2 ∣ dd := by
      intro h2
      have h2T : 2 ∣ T := h2.trans hddT
      rw [← even_iff_two_dvd] at h2T
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := h2T
      omega
    have hsplit : A - M = dd * (A/dd - M/dd) := by
      have h1 : A = dd * (A/dd) := by
        rw [Nat.mul_comm dd (A/dd)]; exact (Nat.div_mul_cancel hddA).symm
      have h2 : M = dd * (M/dd) := by
        rw [Nat.mul_comm dd (M/dd)]; exact (Nat.div_mul_cancel hddM).symm
      conv_lhs => rw [h1, h2]
      exact (Nat.mul_sub dd (A/dd) (M/dd)).symm
    have h2X : 2 ∣ (A/dd - M/dd) := by
      rw [hsplit] at h2AM
      exact two_dvd_of_dvd_mul_odd hddodd h2AM
    apply h2W
    have hcs : (((A/dd - M/dd) : ℕ) : ℤ) = ((A/dd : ℕ) : ℤ) - ((M/dd : ℕ) : ℤ) :=
      Nat.cast_sub (Nat.div_le_div_right hMeA)
    have hW : ((T/dd : ℕ) : ℤ) * ((A/dd : ℕ) : ℤ) - ((T/dd : ℕ) : ℤ) * ((M/dd : ℕ) : ℤ)
        = ((T/dd : ℕ) : ℤ) * (((A/dd - M/dd) : ℕ) : ℤ) := by
      rw [hcs]; ring
    rw [hW]
    obtain ⟨w, hw⟩ := h2X
    exact ⟨((T/dd : ℕ) : ℤ) * (w : ℤ), by rw [hw]; push_cast; ring⟩
  · exact hRo

/-- If `2` divides the lane determinant `T*A - B*M`, then it divides the reduced
determinant `W` of the exact criterion (`d` is the fixed divisor). -/
theorem two_dvd_W_of_two_dvd_det {A B M T : ℕ} (hT : 0 < T) (hLe : B * M ≤ T * A)
    (h2 : 2 ∣ T * A - B * M)
    (hddodd : ¬ 2 ∣ (A.gcd M).gcd (B.gcd T)) :
    (2:ℤ) ∣ ((T/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
          * ((A/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
        - ((B/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
          * ((M/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ) := by
  set dd := (A.gcd M).gcd (B.gcd T) with hdd
  obtain ⟨hddA, hddM, hddB, hddT⟩ := dvd_of_fixed (A:=A) (B:=B) (M:=M) (T:=T)
  have hT1 : T = dd * (T/dd) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hddT).symm
  have hA1 : A = dd * (A/dd) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hddA).symm
  have hB1 : B = dd * (B/dd) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hddB).symm
  have hM1 : M = dd * (M/dd) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hddM).symm
  have hTA : T * A = dd^2 * ((T/dd) * (A/dd)) := by
    conv_lhs => rw [hT1, hA1]
    ring
  have hBM : B * M = dd^2 * ((B/dd) * (M/dd)) := by
    conv_lhs => rw [hB1, hM1]
    ring
  have hddpos : 0 < dd := by
    rw [hdd]
    exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hT)
  have hsub : (B/dd) * (M/dd) ≤ (T/dd) * (A/dd) := by
    have h : dd^2 * ((B/dd) * (M/dd)) ≤ dd^2 * ((T/dd) * (A/dd)) := by
      rw [← hBM, ← hTA]; exact hLe
    by_contra hlt
    push Not at hlt
    exact absurd h (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left hlt (by positivity)))
  have hX : 2 ∣ (T/dd) * (A/dd) - (B/dd) * (M/dd) := by
    have h2' : 2 ∣ dd * (dd * ((T/dd) * (A/dd) - (B/dd) * (M/dd))) := by
      have hEq : dd * (dd * ((T/dd) * (A/dd) - (B/dd) * (M/dd)))
          = T * A - B * M := by
        rw [hTA, hBM, ← Nat.mul_sub]; ring
      rw [hEq]; exact h2
    exact two_dvd_of_dvd_mul_odd hddodd (two_dvd_of_dvd_mul_odd hddodd h2')
  have hWz : ((T/dd : ℕ) : ℤ) * ((A/dd : ℕ) : ℤ) - ((B/dd : ℕ) : ℤ) * ((M/dd : ℕ) : ℤ)
      = (((T/dd) * (A/dd) - (B/dd) * (M/dd) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_mul]
  rw [hWz]
  exact_mod_cast hX

/-- **Parity invariant.**  A lane with a constant gcd and an odd slope has an odd
determinant `T*A - B*M`. -/
theorem not_two_dvd_det_of_odd_slope {A B M T : ℕ} (hT : 0 < T) (hB : Odd B)
    (hLe : B * M ≤ T * A)
    (hconst : ∀ k, (A + k*B).gcd (M + k*T) = (A.gcd M).gcd (B.gcd T)) :
    ¬ 2 ∣ T * A - B * M := by
  intro h2
  set dd := (A.gcd M).gcd (B.gcd T) with hdd
  -- `d` and `B/d` are odd
  have hddodd : ¬ 2 ∣ dd := by
    intro hd
    obtain ⟨hddA, _, hddB, _⟩ := dvd_of_fixed (A:=A) (B:=B) (M:=M) (T:=T)
    have h2B : 2 ∣ B := hd.trans hddB
    rw [← even_iff_two_dvd] at h2B
    obtain ⟨s, hs⟩ := hB
    obtain ⟨t, ht⟩ := h2B
    omega
  have h2W := two_dvd_W_of_two_dvd_det (A:=A) (B:=B) (M:=M) (T:=T) hT hLe h2 hddodd
  have h2B : 2 ∣ B / dd := by
    have h := prime_dvd_reduced_slope_of_const (A:=A) (B:=B) (M:=M) (T:=T) hT hconst
      Nat.prime_two (by rw [← hdd]; exact h2W)
    rwa [← hdd] at h
  -- but B/dd is odd
  obtain ⟨hddA, _, hddB, _⟩ := dvd_of_fixed (A:=A) (B:=B) (M:=M) (T:=T)
  have hBdvdodd : ¬ 2 ∣ B / dd := by
    intro hbd
    have h : 2 ∣ dd * (B/dd) := dvd_mul_of_dvd_right hbd dd
    rw [Nat.mul_comm dd (B/dd), Nat.div_mul_cancel hddB] at h
    rw [← even_iff_two_dvd] at h
    obtain ⟨s, hs⟩ := hB
    obtain ⟨t, ht⟩ := h
    omega
  exact hBdvdodd h2B

/-- The value of a division lane. -/
theorem lane_div_value {d : ℕ → Fin (6*T+1)} {x g : ℕ} (hg : g ≠ 1)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) :
    sequence R u (N+x+1) = sequence R u (N+x) / g := by
  have h := hx 0
  simp only [Nat.zero_mul, Nat.add_zero] at h
  rw [OMA.S_oeis_a262922.sequence, if_neg (by rw [h]; exact hg), h]

/-- **Odd periods are impossible** (`period_even` for affine tails with a zero-slope lane). -/
theorem odd_period_impossible {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}
    (hR : 4 ≤ R) (hT : 0 < T) (hu : 0 < u) (hodd : Odd T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (htri : ∀ x, (∃ g, ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) ∨
      (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)))
    (hzero : ∃ x, (d x).val = 0) (hhigh : ∃ x, T ≤ (d x).val) :
    False := by
  classical
  have hRodd : Odd R := odd_period_odd_R hR hT hu hodd hper haff htri hzero hhigh
  obtain ⟨x₀, hx₀, hx₀add⟩ := exists_zero_slope_add hT hu hper haff htri hzero hhigh
  set c := sequence R u (N+x₀) with hc
  set m := N + x₀ + 2 with hm
  have hcodd : Odd c := by
    have h1 := hx₀add m
    have haff' : sequence R u (N+x₀+m*T) = c := by
      rw [affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x₀ m, hx₀, hc,
        Nat.mul_zero, Nat.add_zero]
    rw [haff'] at h1
    have hidx : N + x₀ + m*T + 2 = m * (1 + T) := by rw [hm]; ring
    rw [hidx] at h1
    obtain ⟨s, hs⟩ := hodd
    have h2m : 2 ∣ m * (1 + T) := by
      rw [Nat.add_comm 1 T]
      exact dvd_mul_of_dvd_right ⟨s + 1, by rw [hs]; ring⟩ m
    rcases Nat.even_or_odd c with he | ho
    · exfalso
      rw [even_iff_two_dvd] at he
      have h2 : 2 ∣ c.gcd (m * (1 + T)) := Nat.dvd_gcd he h2m
      rw [h1] at h2
      exact absurd h2 (by norm_num)
    · exact ho
  have hb1 : (d (x₀+1)).val = T := by
    have h := (lane_add hper haff hx₀add).1
    rw [hx₀] at h
    omega
  have ha1 : sequence R u (N+x₀+1) = c + m + R := by
    have h := (lane_add hper haff hx₀add).2
    rw [← hc, ← hm] at h
    exact h
  have hm2 : N+x₀+1+2 = m + 1 := by rw [hm]
  have hm3 : N+x₀+2+2 = m + 2 := by rw [hm]
  have hnotres1 : ¬ (0 < (d (x₀+1)).val ∧ (d (x₀+2)).val = 0 ∧
      T * sequence R u (N+x₀+1) = (d (x₀+1)).val * (N+x₀+1+2)) := by
    rintro ⟨-, -, heq⟩
    rw [ha1, hb1, hm2] at heq
    have h2 : c + m + R = m + 1 := Nat.eq_of_mul_eq_mul_left hT heq
    omega
  rcases htri (x₀+1) with ⟨g₁, hg₁⟩ | hh
  · by_cases hg1 : g₁ = 1
    · -- ADD branch
      have hg1one : ∀ k, (sequence R u (N+(x₀+1)+k*T)).gcd (N+(x₀+1)+k*T+2) = 1 := by
        intro k; rw [hg₁ k, hg1]
      have hb2 : (d (x₀+2)).val = T + T := by
        have h := (lane_add hper haff hg1one).1
        rw [hb1] at h; exact h
      have ha2 : sequence R u (N+x₀+2) = (c + m + R) + (m + 1) + R := by
        have h := (lane_add hper haff hg1one).2
        have hN : N + (x₀+1) = N + x₀ + 1 := by omega
        rw [hN] at h
        have hN2 : N + x₀ + 1 + 1 = N + x₀ + 2 := by omega
        rw [hN2] at h
        rw [ha1, hm2] at h
        exact h
      have hnotres2 : ¬ (0 < (d (x₀+2)).val ∧ (d (x₀+3)).val = 0 ∧
          T * sequence R u (N+x₀+2) = (d (x₀+2)).val * (N+x₀+2+2)) := by
        rintro ⟨-, -, heq⟩
        rw [ha2, hb2, hm3] at heq
        have hT2 : (T + T) * (m + 2) = T * (2 * (m + 2)) := by ring
        rw [hT2] at heq
        have h2 : (c + m + R) + (m + 1) + R = 2 * (m + 2) :=
          Nat.eq_of_mul_eq_mul_left hT heq
        omega
      obtain ⟨g₂, hg₂⟩ : ∃ g, ∀ k,
          (sequence R u (N+(x₀+2)+k*T)).gcd (N+(x₀+2)+k*T+2) = g := by
        rcases htri (x₀+2) with h | h
        · exact h
        · exact absurd h hnotres2
      set A₂ := sequence R u (N+x₀+2) with hA₂
      set M₂ := N+x₀+2+2 with hM₂
      have hB₂ : (d (x₀+2)).val = 2 * T := by rw [hb2]; ring
      have hgk₂ : ∃ g, ∀ k, (A₂ + k*(2*T)).gcd (M₂ + k*T) = g := by
        refine ⟨g₂, fun k => ?_⟩
        have ha : sequence R u (N+(x₀+2)+k*T) = A₂ + k*(2*T) := by
          have h0 := affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x₀+2) k
          rw [h0]
          have hN : N + (x₀+2) = N + x₀ + 2 := by omega
          rw [hN, hA₂, hB₂]
        have hmm : N+(x₀+2)+k*T+2 = M₂ + k*T := by rw [hM₂]; ring
        have hk := hg₂ k
        rw [ha, hmm] at hk
        exact hk
      have hconst : ∀ k, (A₂ + k*(2*T)).gcd (M₂ + k*T)
          = (A₂.gcd M₂).gcd ((2*T).gcd T) := by
        intro k
        obtain ⟨g, hgk⟩ := hgk₂
        rw [← fixed_divisor_eq hgk]
        exact hgk k
      have hdd2T : ((A₂.gcd M₂).gcd ((2*T).gcd T)) ∣ T :=
        (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
      have hddodd : ¬ 2 ∣ (A₂.gcd M₂).gcd ((2*T).gcd T) := by
        intro h2
        have h2T : 2 ∣ T := h2.trans hdd2T
        rw [← even_iff_two_dvd] at h2T
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := h2T
        omega
      have hA₂even : Even A₂ := by
        rw [ha2]
        obtain ⟨s, hs⟩ := hcodd
        exact ⟨s + m + R + 1, by omega⟩
      have hA₂gt : 2 * M₂ ≤ A₂ := by
        have h1 : 2 * M₂ = 2 * (m + 2) := by rw [hm3]
        rw [h1, ha2]
        obtain ⟨s, hs⟩ := hcodd
        omega
      have h2E : 2 ∣ T * A₂ - (2*T) * M₂ := by
        have hEq : T * A₂ - (2*T) * M₂ = T * (A₂ - 2*M₂) := by
          rw [Nat.mul_sub]; ring
        rw [hEq]
        have h2A : 2 ∣ A₂ - 2*M₂ := by
          obtain ⟨s, hs⟩ := hA₂even
          refine ⟨s - M₂, ?_⟩
          omega
        exact dvd_mul_of_dvd_right h2A T
      have h2W := two_dvd_W_of_two_dvd_det (A:=A₂) (B:=2*T) (M:=M₂) (T:=T) hT
        (by
          have h := Nat.mul_le_mul_left T hA₂gt
          calc (2*T) * M₂ = T * (2*M₂) := by ring
            _ ≤ T * A₂ := h) h2E hddodd
      -- the criterion's common-solution test
      have hcommon : ∃ k : ℕ,
          2 ∣ (A₂/((A₂.gcd M₂).gcd ((2*T).gcd T))
            + k*((2*T)/((A₂.gcd M₂).gcd ((2*T).gcd T))))
          ∧ 2 ∣ (M₂/((A₂.gcd M₂).gcd ((2*T).gcd T))
            + k*(T/((A₂.gcd M₂).gcd ((2*T).gcd T)))) := by
        set dd := (A₂.gcd M₂).gcd ((2*T).gcd T) with hdd
        have hddM₂ : dd ∣ M₂ :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        have hddA₂ : dd ∣ A₂ :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
        have hddT : dd ∣ T := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
        have hAeven : 2 ∣ A₂ / dd := by
          obtain ⟨s, hs⟩ := hA₂even
          have h : 2 ∣ A₂ := ⟨s, by omega⟩
          exact two_dvd_of_dvd_mul_odd hddodd (by
            rw [Nat.mul_comm dd (A₂/dd), Nat.div_mul_cancel hddA₂]; exact h)
        have h2Tdd : (2*T)/dd = 2 * (T/dd) := Nat.mul_div_assoc 2 hddT
        have hTodd' : Odd (T/dd) := by
          rcases Nat.even_or_odd (T/dd) with he | ho
          · exfalso
            rw [even_iff_two_dvd] at he
            have h : 2 ∣ dd * (T/dd) := dvd_mul_of_dvd_right he dd
            rw [Nat.mul_comm dd (T/dd), Nat.div_mul_cancel hddT] at h
            rw [← even_iff_two_dvd] at h
            obtain ⟨a, ha⟩ := hodd
            obtain ⟨b, hb⟩ := h
            omega
          · exact ho
        refine ⟨M₂/dd, ?_, ?_⟩
        · rw [h2Tdd]
          have h2k : 2 ∣ (M₂/dd) * (2 * (T/dd)) :=
            dvd_mul_of_dvd_right (dvd_mul_right 2 (T/dd)) (M₂/dd)
          exact Nat.dvd_add hAeven h2k
        · have h : M₂/dd + (M₂/dd)*(T/dd) = (M₂/dd) * (1 + T/dd) := by ring
          rw [h]
          refine dvd_mul_of_dvd_right ?_ (M₂/dd)
          obtain ⟨s, hs⟩ := hTodd'
          exact ⟨s + 1, by omega⟩
      exact (gcd_const_iff (A:=A₂) (B:=2*T) (M:=M₂) (T:=T) hT).mp hconst
        2 Nat.prime_two h2W hcommon
    · -- DIVIDE branch
      have hg2 : 2 ≤ g₁ := by
        have hpos : 0 < sequence R u (N+(x₀+1)) := by
          have h := positive hu R (N+x₀+1)
          simpa [show N+x₀+1 = N+(x₀+1) from by omega] using h
        have hp : 0 < (sequence R u (N+(x₀+1)+0*T)).gcd (N+(x₀+1)+0*T+2) :=
          Nat.gcd_pos_of_pos_left _ (by simpa using hpos)
        rw [hg₁ 0] at hp
        omega
      have hdvd := lane_div_step hper haff hg2 hg₁
      have hb2 : (d (x₀+2)).val = T / g₁ := by
        have h := hdvd.2
        rw [hb1] at h
        exact h
      have ha2 : sequence R u (N+x₀+2) = (c + m + R) / g₁ := by
        have h := lane_div_value (d:=d) (R:=R) (u:=u) (T:=T) (N:=N) (x:=x₀+1) (g:=g₁)
          (by omega : g₁ ≠ 1) hg₁
        have hN : N + (x₀+1) = N + x₀ + 1 := by omega
        rw [hN] at h
        have hN2 : N + x₀ + 1 + 1 = N + x₀ + 2 := by omega
        rw [hN2] at h
        rw [ha1] at h
        exact h
      have hg1T : g₁ ∣ T := by
        have h : g₁ ∣ (d (x₀+1)).val := hdvd.1
        rwa [hb1] at h
      have hg1A : g₁ ∣ c + m + R := by
        rw [← ha1]
        have h := Nat.gcd_dvd_left (sequence R u (N+(x₀+1)+0*T)) (N+(x₀+1)+0*T+2)
        rw [hg₁ 0] at h
        have h' : g₁ ∣ sequence R u (N+(x₀+1)) := by simpa using h
        simpa [show N+(x₀+1) = N+x₀+1 from by omega] using h'
      set E₂ := T * sequence R u (N+x₀+2) - (d (x₀+2)).val * (N+x₀+2+2) with hE₂
      have hscale : g₁ * E₂ = T * (c + R - 2) := by
        rw [hE₂, ha2, hb2, hm3]
        have hX : (c + m + R) / g₁ * g₁ = c + m + R := Nat.div_mul_cancel hg1A
        have h1 : g₁ * (T * ((c + m + R) / g₁)) = T * (c + m + R) := by
          calc g₁ * (T * ((c + m + R) / g₁))
              = T * (((c + m + R) / g₁) * g₁) := by ring
            _ = T * (c + m + R) := by rw [hX]
        have hY : (T/g₁) * g₁ = T := Nat.div_mul_cancel hg1T
        have h2 : g₁ * ((T/g₁) * (m + 2)) = T * (m + 2) := by
          calc g₁ * ((T/g₁) * (m + 2))
              = ((T/g₁) * g₁) * (m + 2) := by ring
            _ = T * (m + 2) := by rw [hY]
        rw [Nat.mul_sub, h1, h2, ← Nat.mul_sub]
        congr 1
        omega
      have hE2even : 2 ∣ E₂ := by
        have h2cR : 2 ∣ T * (c + R - 2) := by
          obtain ⟨s, hs⟩ := hcodd
          obtain ⟨t, ht⟩ := hRodd
          refine ⟨T * (s + t), ?_⟩
          have hcR : c + R - 2 = 2 * (s + t) := by omega
          rw [hcR]; ring
        have hg1odd : ¬ 2 ∣ g₁ := by
          intro h2
          have h2T : 2 ∣ T := h2.trans hg1T
          rw [← even_iff_two_dvd] at h2T
          obtain ⟨a, ha⟩ := hodd
          obtain ⟨b, hb⟩ := h2T
          omega
        exact two_dvd_of_dvd_mul_odd hg1odd (by rw [hscale]; exact h2cR)
      have hE2pos : 0 < E₂ := by
        rcases Nat.eq_zero_or_pos E₂ with h | h
        · exfalso
          rw [h, Nat.mul_zero] at hscale
          have hpos : 0 < T * (c + R - 2) := by
            obtain ⟨s, hs⟩ := hcodd
            have hc2 : 0 < c + R - 2 := by omega
            exact Nat.mul_pos hT hc2
          omega
        · exact h
      have hnotres2 : ¬ (0 < (d (x₀+2)).val ∧ (d (x₀+3)).val = 0 ∧
          T * sequence R u (N+x₀+2) = (d (x₀+2)).val * (N+x₀+2+2)) := by
        rintro ⟨-, -, heq⟩
        have h0 : E₂ = 0 := by rw [hE₂]; omega
        omega
      set A₂ := sequence R u (N+x₀+2) with hA₂
      set M₂ := N+x₀+2+2 with hM₂
      set B₂ := (d (x₀+2)).val with hB₂
      have hB₂odd : Odd B₂ := by
        rw [hB₂]
        have hb2' : (d (x₀+2)).val = T / g₁ := hb2
        rw [hb2']
        rcases Nat.even_or_odd (T/g₁) with he | ho
        · exfalso
          rw [even_iff_two_dvd] at he
          have h : 2 ∣ g₁ * (T/g₁) := dvd_mul_of_dvd_right he g₁
          have h2 : g₁ * (T/g₁) = T := by
            calc g₁ * (T/g₁) = (T/g₁) * g₁ := by ring
              _ = T := Nat.div_mul_cancel hg1T
          rw [h2] at h
          rw [← even_iff_two_dvd] at h
          obtain ⟨a, ha⟩ := hodd
          obtain ⟨b, hb⟩ := h
          omega
        · exact ho
      have hgk₂ : ∃ g, ∀ k, (A₂ + k*B₂).gcd (M₂ + k*T) = g := by
        rcases htri (x₀+2) with ⟨g, hg⟩ | h
        · refine ⟨g, fun k => ?_⟩
          have ha : sequence R u (N+(x₀+2)+k*T) = A₂ + k*B₂ := by
            have h0 := affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x₀+2) k
            rw [h0]
            have hN : N + (x₀+2) = N + x₀ + 2 := by omega
            rw [hN]
          have hmm : N+(x₀+2)+k*T+2 = M₂ + k*T := by rw [hM₂]; ring
          calc (A₂ + k*B₂).gcd (M₂ + k*T)
              = (sequence R u (N+(x₀+2)+k*T)).gcd (N+(x₀+2)+k*T+2) := by rw [ha, hmm]
            _ = g := hg k
        · exact absurd h hnotres2
      have hconst₂ : ∀ k, (A₂ + k*B₂).gcd (M₂ + k*T) = (A₂.gcd M₂).gcd (B₂.gcd T) := by
        intro k
        obtain ⟨g, hgk⟩ := hgk₂
        rw [← fixed_divisor_eq hgk]
        exact hgk k
      have hdet : T * A₂ - B₂ * M₂ = E₂ := by rw [hE₂, hA₂, hM₂, hB₂]
      have hpos' : 0 < E₂ := hE2pos
      rw [← hdet] at hpos'
      have hinv := not_two_dvd_det_of_odd_slope (A := A₂) (B := B₂) (M := M₂) (T := T)
        hT hB₂odd (by omega) hconst₂
      exact hinv (by rw [hdet]; exact hE2even)
  · exact absurd hh hnotres1

/-- `(i+1)*i = i*(i-1) + 2*i` (natural subtraction, valid also at `i = 0`). -/
theorem succ_mul_self {i : ℕ} : (i+1)*i = i*(i-1) + 2*i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; ring
  · have hle : i ≤ i*i := by
      have hh := Nat.mul_le_mul_left i h
      rwa [Nat.mul_one] at hh
    have h1 : (i+1)*i = i*i + i := by ring
    have h2 : i*(i-1) = i*i - i := by rw [Nat.mul_sub i i 1, Nat.mul_one]
    rw [h1, h2]
    omega

/-- **A division-free excursion forces `R <= 3`.**

If `x₀` is a flat lane that adds, the lanes `x₀+1, ..., x₀+n-1` also add (the excursion has no
division before its reset), and lane `x₀+n` is a reset, then `R <= 3`.  The value and the slope
at lane `x₀+j` are `c + j*m + j*R + j*(j-1)/2` and `j*T`; the reset at `j = n` gives
`c + n*R = n*(n+1)/2`; the slope bound `n*T <= 6*T` gives `n <= 6`, and `c >= 1` then forces
`R <= 3`.  Equivalently: **for `R >= 4` every excursion contains a division**. -/
theorem divide_free_excursion_R_le_three {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}
    (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x₀ n : ℕ} (hn : 1 ≤ n)
    (hzero : (d x₀).val = 0)
    (hadd₀ : ∀ k, (sequence R u (N+x₀+k*T)).gcd (N+x₀+k*T+2) = 1)
    (hadds : ∀ i, 1 ≤ i → i < n → ∀ k,
      (sequence R u (N+(x₀+i)+k*T)).gcd (N+(x₀+i)+k*T+2) = 1)
    (hreset : T * sequence R u (N+x₀+n) = (d (x₀+n)).val * (N+x₀+n+2)) :
    R ≤ 3 := by
  classical
  set c := sequence R u (N+x₀) with hc
  set m := N + x₀ + 2 with hm
  have hg : ∀ i, i < n → ∀ k,
      (sequence R u (N+(x₀+i)+k*T)).gcd (N+(x₀+i)+k*T+2) = 1 := by
    intro i hi k
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa using hadd₀ k
    · exact hadds i h hi k
  -- the slope at lane `x₀+j` is `j*T`
  have hB : ∀ j ≤ n, (d (x₀+j)).val = j*T := by
    intro j hj
    induction j with
    | zero => simpa using hzero
    | succ i ih =>
      have h1 := (lane_add (d:=d) hper haff (hg i (by omega))).1
      have e : x₀ + i + 1 = x₀ + (i+1) := by omega
      rw [e] at h1
      rw [ih (by omega)] at h1
      rw [h1]; ring
  -- the value at lane `x₀+j`, doubled
  have hA : ∀ j ≤ n, 2 * sequence R u (N+x₀+j)
      = 2*c + 2*(j*m) + j*(j-1) + 2*(j*R) := by
    intro j hj
    induction j with
    | zero => simp [hc]
    | succ i ih =>
      have h1 := (lane_add (d:=d) hper haff (hg i (by omega))).2
      have e1 : N + (x₀+i) + 1 = N + x₀ + (i+1) := by omega
      have e2 : N + (x₀+i) = N + x₀ + i := by omega
      have e3 : N + x₀ + i + 2 = m + i := by rw [hm]; omega
      rw [e1, e2, e3] at h1
      have h1' : 2 * sequence R u (N + x₀ + (i+1))
          = 2 * sequence R u (N + x₀ + i) + 2 * (m + i) + 2 * R := by
        rw [h1]; ring
      rw [ih (by omega)] at h1'
      rw [h1']
      simp only [Nat.add_sub_cancel]
      rw [succ_mul_self]
      ring
  -- the reset equation
  have hRn : sequence R u (N+x₀+n) = n * (m + n) := by
    have h := hreset
    rw [hB n le_rfl] at h
    have hidx : N + x₀ + n + 2 = m + n := by rw [hm]; omega
    rw [hidx] at h
    have h2 : T * sequence R u (N+x₀+n) = T * (n * (m+n)) := by
      rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_left hT h2
  -- `2*(c + n*R) = n*(n+1)`
  have hEq : 2*(c + n*R) = n*(n+1) := by
    have hAn := hA n le_rfl
    rw [hRn] at hAn
    have h2 : 2*(n*(m+n)) = 2*(n*m) + 2*(n*n) := by ring
    have hk : 2*(n*n) = 2*c + n*(n-1) + 2*(n*R) := by
      rw [h2] at hAn
      omega
    have hA1 : 2*(c + n*R) + n*(n-1) = 2*(n*n) := by
      rw [hk]; ring
    have hA2 : n*(n+1) + n*(n-1) = 2*(n*n) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; ring
      · have hle : n ≤ n*n := by
          have hh := Nat.mul_le_mul_left n h
          rwa [Nat.mul_one] at hh
        have h1 : n*(n+1) = n*n + n := by ring
        have h2 : n*(n-1) = n*n - n := by rw [Nat.mul_sub n n 1, Nat.mul_one]
        rw [h1, h2]
        omega
    exact Nat.add_right_cancel (hA1.trans hA2.symm)
  -- the slope bound
  have hn6 : n ≤ 6 := by
    have hb := Nat.le_of_lt_succ (d (x₀+n)).isLt
    rw [hB n le_rfl] at hb
    exact Nat.le_of_mul_le_mul_right (by omega) hT
  -- the value is positive
  have hc1 : 1 ≤ c := by
    rw [hc]; exact positive hu R (N+x₀)
  -- conclude
  have hEqD : 2*c + 2*(n*R) = n*(n+1) := by
    have h := hEq
    rw [Nat.mul_add] at h
    exact h
  have h1 : 2 * (n*R) ≤ n*(n+1) := by
    rw [← hEqD]; omega
  have h2 : 2*R ≤ n+1 := by
    have h3 : n * (2*R) ≤ n*(n+1) := by
      calc n * (2*R) = 2*(n*R) := by ring
        _ ≤ n*(n+1) := h1
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

/-! ## The excursion argument -/

/-- **No lane system in which every lane is an addition, a reset, or a division
of slope `0`.**  This is what remains of `R1.H2` once a lane of positive slope
with a constant gcd `>= 2` is assumed absent. -/
theorem no_add_only {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}
    (hR : 4 ≤ R) (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hzero : ∃ n, (d n).val = 0)
    (hhigh : ∃ n, T ≤ (d n).val)
    (hclass : ∀ x, (∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1) ∨
                   (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
                     T * sequence R u (N+x) = (d x).val * (N+x+2)) ∨
                   ((d x).val = 0 ∧ ∃ g, 2 ≤ g ∧
                     ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g)) :
    False := by
  classical
  -- a zero lane inside one period
  have hz0 : ∃ x, x < T ∧ (d x).val = 0 := by
    obtain ⟨n₀, hn₀⟩ := hzero
    refine ⟨n₀ % T, Nat.mod_lt n₀ hT, ?_⟩
    have hd := d_period (d := fun m => (d m).val) (fun m => by rw [hper]) (n₀ % T) (n₀ / T)
    have hcomm : n₀ % T + n₀ / T * T = n₀ := by
      rw [Nat.mul_comm]; exact Nat.mod_add_div n₀ T
    rw [hcomm] at hd
    rw [← hd]; exact hn₀
  -- a zero lane that is an addition, or else the slopes are all zero
  have key : ∃ p, (d p).val = 0 ∧ ∀ k, (sequence R u (N+p+k*T)).gcd (N+p+k*T+2) = 1 := by
    by_cases h : ∃ p, (d p).val = 0 ∧ ∀ k, (sequence R u (N+p+k*T)).gcd (N+p+k*T+2) = 1
    · exact h
    · exfalso
      obtain ⟨x₀, hx₀lt, hx₀⟩ := hz0
      have hdivg : ∀ x, (d x).val = 0 → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g := by
        intro x hx
        rcases hclass x with hh | hh | hh
        · exact absurd ⟨x, hx, hh⟩ h
        · omega
        · exact hh.2
      have hall : ∀ k, (d (x₀ + k)).val = 0 := by
        intro k
        induction k with
        | zero => simpa using hx₀
        | succ k ih =>
          obtain ⟨g, hg, hgcd⟩ := hdivg (x₀ + k) ih
          exact lane_div_zero hper haff hg hgcd ih
      obtain ⟨y, hy⟩ := hhigh
      have hy0 : (d y).val = 0 := by
        by_cases hle : x₀ ≤ y
        · have hy' : y = x₀ + (y - x₀) := by omega
          rw [hy']; exact hall _
        · have hgt : y < x₀ := by omega
          have hy' : y + T = x₀ + (y + T - x₀) := by omega
          have h1 : (d (y + T)).val = 0 := by
            rw [hy']
            exact hall _
          have h2 := d_period (d := fun m => (d m).val) (fun m => by rw [hper]) y 1
          rw [one_mul] at h2
          rw [← h2]; exact h1
      omega
  obtain ⟨p, hpz, hpadd⟩ := key
  -- the slopes along a run of additions are `0, T, 2T, ...`
  have slope_run : ∀ i, (∀ m < i, ∀ k, (sequence R u (N+(p+m)+k*T)).gcd (N+(p+m)+k*T+2) = 1)
      → (d (p+i)).val = i*T := by
    intro i
    induction i with
    | zero => intro _; simpa using hpz
    | succ i ih =>
      intro h
      have hb : (d (p+i)).val = i*T := ih (fun m hm => h m (by omega))
      have ha := (lane_add hper haff (h i (by omega))).1
      have hpi : p + (i+1) = p+i+1 := by omega
      rw [hpi, ha, hb]; ring
  -- the first lane which is not an addition
  have hex : ∃ i, ¬ ∀ k, (sequence R u (N+(p+i)+k*T)).gcd (N+(p+i)+k*T+2) = 1 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ m < 7, ∀ k, (sequence R u (N+(p+m)+k*T)).gcd (N+(p+m)+k*T+2) = 1 := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]; exact hpadd
      · exact hcon m
    have h7 : (d (p+7)).val = 7*T := slope_run 7 hall
    have := (d (p+7)).isLt
    omega
  set j := Nat.find hex with hjdef
  have hjnotadd : ¬ ∀ k, (sequence R u (N+(p+j)+k*T)).gcd (N+(p+j)+k*T+2) = 1 := by
    rw [hjdef]; exact Nat.find_spec hex
  have hjmin : ∀ i < j, ∀ k, (sequence R u (N+(p+i)+k*T)).gcd (N+(p+i)+k*T+2) = 1 := by
    intro i hi
    by_contra h
    have h1 := Nat.find_min' hex h
    omega
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h] at hjnotadd; exact absurd hpadd hjnotadd
    · exact h
  have hjle6 : j ≤ 6 := by
    by_contra hcon
    have h7 : 7 ≤ j := by omega
    have hall : ∀ m < 7, ∀ k, (sequence R u (N+(p+m)+k*T)).gcd (N+(p+m)+k*T+2) = 1 :=
      fun m hm => hjmin m (by omega)
    have h7T : (d (p+j)).val = j*T := slope_run j hjmin
    have hge : 7*T ≤ (d (p+j)).val := by rw [h7T]; exact Nat.mul_le_mul_right T h7
    have := (d (p+j)).isLt
    omega
  -- lane `p+j` is a reset
  have hres : (d (p+j)).val = j*T ∧ (d (p+j+1)).val = 0 ∧
      T * sequence R u (N+(p+j)) = (d (p+j)).val * (N+(p+j)+2) := by
    have hbj : (d (p+j)).val = j*T := slope_run j hjmin
    have hbpos : 0 < (d (p+j)).val := by rw [hbj]; exact Nat.mul_pos hjpos hT
    rcases hclass (p+j) with h | h | h
    · exact absurd h hjnotadd
    · exact ⟨hbj, h.2.1, h.2.2⟩
    · omega
  -- the determinant
  let E : ℕ → ℤ := fun x =>
    (T:ℤ) * (sequence R u (N+x) : ℤ) - ((d x).val : ℤ) * ((N+x+2 : ℕ) : ℤ)
  have E_add : ∀ x, (∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1) →
      E (x+1) = E x + (T:ℤ)*((R:ℤ)-1) - ((d x).val : ℤ) := by
    intro x hx
    obtain ⟨hb, ha⟩ := lane_add hper haff hx
    have h1 : N + (x+1) = N + x + 1 := by omega
    simp only [E, h1, hb, ha]
    push_cast
    ring
  have E_run : ∀ m ≤ j, 2 * E (p+m) = 2 * E p + 2*((m:ℤ)*((T:ℤ)*((R:ℤ)-1)))
      - (T:ℤ)*((m:ℤ)*((m:ℤ)-1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hb : ((d (p+m)).val : ℤ) = (m:ℤ)*(T:ℤ) := by
        have h := slope_run m (fun i hi => hjmin i (by omega))
        have h' : ((d (p+m)).val : ℤ) = ((m*T : ℕ) : ℤ) := by exact_mod_cast h
        push_cast at h' ⊢
        linarith
      have hpm : p + (m+1) = p+m+1 := by omega
      have hstep : E (p+(m+1)) = E (p+m) + (T:ℤ)*((R:ℤ)-1) - (m:ℤ)*(T:ℤ) := by
        have h := E_add (p+m) (hjmin m (by omega))
        rw [hpm, h, hb]
      rw [hstep]
      push_cast
      linear_combination ih'
  have hzeroE : E (p+j) = 0 := by
    have h := hres.2.2
    have h' : (T:ℤ) * (sequence R u (N+(p+j)) : ℤ)
        = ((d (p+j)).val : ℤ) * ((N+(p+j)+2 : ℕ) : ℤ) := by exact_mod_cast h
    simp only [E]; linarith
  have hEp : E p = (T:ℤ) * (sequence R u (N+p) : ℤ) := by
    simp only [E, hpz]; ring
  have hr := E_run j le_rfl
  rw [hzeroE, hEp] at hr
  have hTpos : (0:ℤ) < T := by exact_mod_cast hT
  have hA : (1:ℤ) ≤ (sequence R u (N+p) : ℤ) := by
    have := positive hu R (N+p); exact_mod_cast this
  have hj1 : (1:ℤ) ≤ (j:ℤ) := by exact_mod_cast hjpos
  have hj6 : (j:ℤ) ≤ 6 := by exact_mod_cast hjle6
  have hR4 : (4:ℤ) ≤ (R:ℤ) := by exact_mod_cast hR
  have hkey : (T:ℤ) * ((j:ℤ) * ((j:ℤ)+1-2*(R:ℤ))) = 2 * ((T:ℤ) * (sequence R u (N+p) : ℤ)) := by
    linarith
  have hkey2 : (j:ℤ) * ((j:ℤ)+1-2*(R:ℤ)) = 2 * (sequence R u (N+p) : ℤ) := by
    nlinarith [hkey, hTpos]
  nlinarith [hkey2, hA, hj1, hj6, hR4]

/-- The lane trichotomy derived from the recurrence. -/
theorem lane_trichotomy {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hu : 0 < u) (x : ℕ) :
    (∃ g, ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) ∨
    (0 < (d x).val ∧ (d (x+1)).val = 0 ∧ T * sequence R u (N+x) = (d x).val * (N+x+2)) := by
  have hc : 0 < sequence R u (N+x+1) := positive hu R (N+x+1)
  have hn : 0 < N+x+2 := by omega
  have hconv : ∀ k : ℕ, (sequence R u (N+x) + k*(d x).val).gcd (N+x+2+k*T)
      = (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) := by
    intro k
    rw [show N+x+2+k*T = N+x+k*T+2 by omega,
      affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x k]
  have hstep : ∀ k : ℕ, sequence R u (N+x+1) + k*(d (x+1)).val =
      if (sequence R u (N+x) + k*(d x).val).gcd (N+x+2+k*T) = 1
      then (sequence R u (N+x) + k*(d x).val) + (N+x+2+k*T) + R
      else (sequence R u (N+x) + k*(d x).val) /
        (sequence R u (N+x) + k*(d x).val).gcd (N+x+2+k*T) := by
    intro k
    have h1 : sequence R u (N+x+k*T) = sequence R u (N+x) + k*(d x).val :=
      affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x k
    have h2 : sequence R u (N+x+k*T+1) = sequence R u (N+x+1) + k*(d (x+1)).val := by
      have hidx : N+x+k*T+1 = N+(x+1)+k*T := by ring
      rw [hidx, affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x+1) k]
      simp only [← Nat.add_assoc]
    rw [← h2, ← h1, show N+x+2+k*T = N+x+k*T+2 by omega, OMA.S_oeis_a262922.sequence]
  rcases affine_lane_gcd_or_reset (a := sequence R u (N+x)) (b := (d x).val)
    (c := sequence R u (N+x+1)) (d := (d (x+1)).val) (n := N+x+2) hc hn hstep with h | h
  · left
    obtain ⟨g, hg⟩ := h
    exact ⟨g, fun k => by rw [← hconv k]; exact hg k⟩
  · exact Or.inr h

/-- The mixed case with **at most one** reset lane in a period (so exactly one,
by `exists_reset`) and an **even** period. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) →
    (∀ x y, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      0 < (d y).val → (d (y+1)).val = 0 →
        T * sequence R u (N+y) = (d y).val * (N+y+2) → x = y) →
    Even T → False

/-- The mixed case with **at least two** distinct reset lanes in a period and an
**even** period. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x y, x ≠ y ∧ (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) ∧
      (0 < (d y).val ∧ (d (y+1)).val = 0 ∧
        T * sequence R u (N+y) = (d y).val * (N+y+2))) →
    Even T → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1.H2 := by
  intro h1 h2 R u T N hR hu hT d hdata hzero
  obtain ⟨hper, haff, hstep, r, hrT, hrr⟩ := hdata
  -- odd periods are impossible (`odd_period_impossible`)
  have hTeven : Even T := by
    rcases Nat.even_or_odd T with he | ho
    · exact he
    · exact False.elim (odd_period_impossible hR hT hu ho hper haff
        (fun x => lane_trichotomy hper haff hu x) hzero ⟨r, hrr⟩)
  -- every lane is an addition, a reset, or a division of constant gcd
  by_cases hdp : ∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g
  · by_cases htwo : ∃ x y, x ≠ y ∧ (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) ∧
      (0 < (d y).val ∧ (d (y+1)).val = 0 ∧
        T * sequence R u (N+y) = (d y).val * (N+y+2))
    · exact h2 R u T N d hR hu hT hper haff hdp htwo hTeven
    · refine h1 R u T N d hR hu hT hper haff hdp
        (exists_reset hT hu hper haff (fun x => lane_trichotomy hper haff hu x)
          hzero ⟨r, hrr⟩) ?_ hTeven
      intro x y hx1 hx2 hx3 hy1 hy2 hy3
      by_contra hne
      exact htwo ⟨x, y, hne, ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩⟩
  · refine no_add_only hR hT hu hper haff hzero ⟨r, hrr⟩ ?_
    intro x
    rcases lane_trichotomy hper haff hu x with ⟨g, hg⟩ | hres
    · by_cases hg1 : g = 1
      · left
        intro k
        rw [hg k, hg1]
      · right; right
        have hg2 : 2 ≤ g := by
          have hp : 0 < (sequence R u (N+x+0*T)).gcd (N+x+0*T+2) :=
            Nat.gcd_pos_of_pos_left _ (by simpa using positive hu R (N+x))
          rw [hg 0] at hp
          omega
        refine ⟨?_, g, hg2, hg⟩
        by_contra hpos
        exact hdp ⟨x, Nat.pos_of_ne_zero hpos, g, hg2, hg⟩
    · exact Or.inr (Or.inl hres)

end OMA.R_oeis_a262922_R1_H2_R1
