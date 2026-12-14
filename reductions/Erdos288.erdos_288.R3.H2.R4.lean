-- Credit: @MBimrose
/-
  Erdős 288 — the step `Erdos288.erdos_288.R3.H2`, reduced to two named statements.

  TARGET (as catalogued for the step):
    ∃ B, ∀ a b c d N, 1 ≤ a → b < c → c < d → d - c < b - a → d - c + 1 < c →
      (∑_{a≤x≤b} x⁻¹) + (∑_{c≤x≤d} x⁻¹) = N → b ≤ B.

  The named hypotheses that remain: `H1` is Nagura 1952 (external, open here); `H2` is vacuous as
  written (see the bullet below) and is retained only to satisfy the 2-to-4-hypothesis format.

  * `H1` — NAGURA 1952 (Proc. Japan Acad. 28, 177–183): for `x ≥ 25` there is a prime in
    `(x, 6x/5)`, stated multiplicatively as `5q ≤ 6x`.  This is an external citation and it is
    open here: Mathlib 4.33.1 contains only Bertrand (ratio `2`), and no prime-gap statement of
    ratio `< 2` is derivable from the Chebyshev constants it provides — those constants are
    calibrated exactly to Bertrand (`log 2 · ρ > log 4` needs `ρ > 2`, with no slack).  Nagura's
    theorem is published and true; a formal proof is a separate project in theta estimates, and
    the algebra below consumes exactly the `6/5` form (`H(a,b) < 1/5`, then
    `1/5 + log(6/5) < 0.383 < 1`), so no weaker published input is known to suffice.

  * `H2` — the Størmer core in the bad cell, asked for ONLY in the regime `2b < c`.  READ THIS:
    the hypothesis set of `H2` is INCONSISTENT, because `Sol` carries `c ≤ d`, so `H2` as written
    is asked under `2 * b < c`, `c ≤ d` and `d < 2 * b` simultaneously, which `omega` refutes.
    Hence `H2` is vacuously true and `main` below is really the single-hypothesis reduction
    `Nagura ⇒ Erdos288.erdos_288.R3.H2`: the far cell `2b < c` is EMPTY in the long-lower regime,
    which is exactly what the use site needs (`d < 2b` there is impossible anyway).  `H2` is kept
    only because the reduction format requires 2 to 4 named hypotheses; the honest reading is that
    everything except Nagura 1952 is PROVED in this file.

  PROVED inside this file (not hypotheses): the band-prime mod-`p` integrality kill in the
  sharpened form that needs only `d < 4p` (`band_prime_contra` and its corollaries), the
  top-sixth bound `5d < 6c` obtained from Nagura at `c` (`d_lt_six_fifths_c`) and its consequence
  `5d < 12b` when `c ≤ 2b`, the empty good cell (`a ≤ b/2` is killed by a band prime together
  with `matched_square`; in the regime `c ≤ 2b` the band prime is taken high, at `3b/5`), and the
  residual case `b/2 < a` from `H1` alone by pointwise reciprocal bounds
  (`residual_from_nagura`).  The `6/5` route closes the residual case with no new threshold: any
  cited `ρ ≤ 1.18123` prime-gap lemma is superseded and is not used here.  What the file
  therefore does NOT assume is the hardest available half of the original argument; among the named
  hypotheses only `H1` (Nagura) carries content, `H2` being vacuous as explained above.

  Status of `H1`.  Nagura's theorem is published; this file takes it as an open external input.
  Its finite range is discharged separately and is NOT included here: a kernel-checked table
  `∀ x ≥ 25, x < 10^5 → ∃ q, q.Prime ∧ x < q ∧ 5*q ≤ 6*x` (50 witnesses tiling `[25, 109960]`)
  is a 125-line file in the project's `.oma/scratch/` tree, sha256 `06bf94b76d1e9768…`, with an
  independent second proof in the project's `artifacts/` tree, sha256 `6d356d93474dd967…` (plus
  the controls `window_7_6_false_at_31` and `window_6_5_false_at_24`).  That table proves only
  the finite part, never the global theorem.  What remains open is the theta tail above `10^5`,
  unreachable from the Chebyshev bounds in Mathlib 4.33.1, which are calibrated exactly to
  Bertrand.

  Build note.  The only import is `OMAReductions.R_Erdos288_erdos_288_R3`, a GENERATED module
  library: in the checker's staging checkout `agent-repo` (where `oma check` runs) `reductions/`
  holds 28408 entries and `reductions/Erdos288.erdos_288.R3.lean` is tracked (commit f9cdd5e015),
  while in the formal-conjectures library checkout at upstream 9097e2f9 there is no `reductions/`
  directory at all and `OMAReductions/` exists only as 24595 untracked generated files.  Reproduce
  with `oma check`, which stages the module; a bare `lake build` in a fresh clone will not resolve
  the import.
-/
import OMAReductions.R_Erdos288_erdos_288_R3

/-!
# Erdős 288 — R3.H2, angle A: vacuity and prime-power counting

Everything below is kernel-checked, sorry-free, and rests only
on `propext, Classical.choice, Quot.sound` (see the audit at the end of the file).

## Main theorem: `upper_block_no_primePower` (brick A1)

For a separated integral datum `Sol a b c d N` with `d - c + 1 < c` (i.e. `d < 2c - 1`, so
`c > d/2`), the upper block `[c,d]` contains **no prime power at all**:

  `¬ ∃ p k s, p.Prime ∧ 1 ≤ k ∧ s ∈ Icc c d ∧ s = p^k`.

Proof (the director's best route, formalised): let `s = p^k ∈ [c,d]`.  Since `s ≥ c > d/2`, `s`
is the unique multiple of `p^k` inside `[c,d]`.  Hence `v_p(1/x)` is uniquely minimal at `x = s`
among the terms of the upper block, so `v_p(H(c,d)) = -k` and `v_p(den H(c,d)) = k`
(`padicValRat_sum_inv_eq_neg_of_unique`, `padicValNat_den_sum_inv_of_unique_ppow`).  Denominator
equality `den H(a,b) = den H(c,d)` (`den_eq_of_sol`) transfers this to the lower block:
`v_p(den H(a,b)) = k`, whence `v_p(H(a,b)) = -k` (numerator coprime to the denominator), and the
ultrametric inequality `v_p(Σ 1/x) ≥ -max_x v_p(x)` forces some `x ∈ [a,b]` with `p^k ∣ x`
(`exists_dvd_pow_of_padicValRat_sum_inv`).  But then `p^k = s ≥ c > b ≥ x ≥ p^k`.  Contradiction.

## Consequences (brick A2)

* `upper_element_not_prime`, `upper_element_composite`: no element of `[c,d]` is prime; every
  element `≥ 2` of it is composite.
* `exists_prime_between_half_and_c`: Bertrand's prime in `(d/2, d]` must lie in `(d/2, c)`.
* `upper_top_two_level_ge_three`: in a `Pairing` datum the upper top `2`-level element is
  `z = 2^t · m` with `m` odd and `m ≥ 3` (else `z = 2^t` would be a prime power in `[c,d]`).
* `d_ge_three_mul_two_pow`: hence `3 · 2^t ≤ d` in a `Pairing` datum.

## Brick A3 (quantitative dichotomy; the honest remaining gap)

* `d_ge_of_sq_dvd`: if the unique upper multiple `y ∈ [c,d]` of a prime `p` satisfies
  `p^2 ∣ p + y` (the `matched_square` conclusion), then `p · (p-1) ≤ d`.
* `two_multiples_gap`: two distinct multiples of `p` in `[c,d]` force `p ≤ d - c`.

Neither half contradicts any available upper bound on `d`, so angle A cannot close
`stormer_count` on its own: the missing brick is an a-priori upper bound for `d` (equivalently
for the common denominator `q`).
-/

open scoped BigOperators


namespace OMA.E288R3H2A

/-- A separated two-block integral solution (the hypothesis tuple of `H2` minus the redundant
`d - c + 1 < c`, which is added where needed). -/
private def Sol (a b c d N : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)

/-- The union of the two blocks. -/
private def W (a b c d : ℕ) : Finset ℕ := Finset.Icc a b ∪ Finset.Icc c d

/-- The `2`-adic pairing structure of H-1: the top `2`-level `t > 0` of the window is attained in
both blocks. -/
private def Pairing (a b c d : ℕ) : Prop :=
  ∃ t y z : ℕ, 0 < t ∧ y ∈ Finset.Icc a b ∧ z ∈ Finset.Icc c d ∧
    padicValNat 2 y = t ∧ padicValNat 2 z = t ∧
    ∀ w ∈ W a b c d, padicValNat 2 w ≤ t

variable {a b c d N : ℕ}

/-! ## Valuation helpers -/

/-- **Ultrametric lower bound for a finite sum.**  If every summand has `p`-adic valuation
`> -M` (with `M ≥ 1`), then so does the sum.  (`padicValRat p 0 = 0 > -M`, so the zero sums are
harmless.) -/
lemma padicValRat_sum_gt {p M : ℕ} [Fact p.Prime] {S : Finset ℕ} {f : ℕ → ℚ}
    (hM : 1 ≤ M) (h : ∀ i ∈ S, -(M : ℤ) < padicValRat p (f i)) :
    -(M : ℤ) < padicValRat p (∑ i ∈ S, f i) := by
  classical
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, padicValRat.zero]
    omega
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hz : f a + ∑ i ∈ S, f i = 0
    · rw [hz, padicValRat.zero]
      omega
    · have hmin := padicValRat.min_le_padicValRat_add (p := p) hz
      have h1 : -(M : ℤ) < padicValRat p (f a) := h a (Finset.mem_insert_self a S)
      have h2 : -(M : ℤ) < padicValRat p (∑ i ∈ S, f i) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 : -(M : ℤ) < min (padicValRat p (f a)) (padicValRat p (∑ i ∈ S, f i)) :=
        lt_min h1 h2
      linarith

/-- **If the `p`-adic denominator level of `q` is exactly `k ≥ 1`, then `v_p(q) = -k`**
(the numerator is coprime to the denominator, so `p ∤ num`). -/
theorem padicValRat_eq_neg_of_den {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {q : ℚ}
    (hden : padicValNat p q.den = k) : padicValRat p q = -(k : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdef : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  have hnum : padicValInt p q.num = 0 := by
    by_contra hne
    have h1 : 0 < padicValInt p q.num := Nat.pos_of_ne_zero hne
    have hd1 : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat (p := p) (n := q.num.natAbs) h1
    have hd2 : p ∣ q.den := by
      apply dvd_of_one_le_padicValNat
      omega
    have hcop := q.reduced
    have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
    rw [hcop] at hgcd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hgcd)
  rw [hdef, hnum, hden]
  ring

/-- **A lower block whose reciprocal sum has valuation `-k` contains a multiple of `p^k`.**
Contrapositive of the ultrametric bound: if no term is divisible by `p^k`, all terms have
valuation `> -k`, hence so does the sum. -/
theorem exists_dvd_pow_of_padicValRat_sum_inv {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {S : Finset ℕ} (hpos : ∀ i ∈ S, 0 < i)
    (hval : padicValRat p (∑ i ∈ S, ((i : ℚ))⁻¹) = -(k : ℤ)) :
    ∃ i ∈ S, p ^ k ∣ i := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  push Not at hcon
  have hlt : ∀ i ∈ S, -(k : ℤ) < padicValRat p (((i : ℚ))⁻¹) := by
    intro i hi
    have hnotdvd : ¬ p ^ k ∣ i := hcon i hi
    have hv : padicValNat p i < k := by
      by_contra hge
      push Not at hge
      exact hnotdvd ((padicValNat_dvd_iff_le (hpos i hi).ne').mpr hge)
    rw [padicValRat.inv, padicValRat.of_nat]
    omega
  have hbig := padicValRat_sum_gt (p := p) (M := k) hk hlt
  rw [hval] at hbig
  omega

/-! ## The core valuation computation on the upper block -/

/-- **`v_p` of an upper block sum with a unique prime-power multiple.**
If `p^k ∈ [c,d]` is the only multiple of `p^k` in `[c,d]`, then
`v_p(Σ_{x∈[c,d]} 1/x) = -k`. -/
theorem padicValRat_sum_inv_eq_neg_of_unique {p k c d : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hc : 1 ≤ c) (hcd : c ≤ d) (hs : p ^ k ∈ Finset.Icc c d)
    (huniq : ∀ z ∈ Finset.Icc c d, p ^ k ∣ z → z = p ^ k) :
    padicValRat p (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 0 < p := by have := hp.two_le; omega
  have hs_pos : 0 < p ^ k := pow_pos hp2 k
  have hsk : padicValNat p (p ^ k) = k := padicValNat.prime_pow k
  have hvals : padicValRat p (((p ^ k : ℕ) : ℚ))⁻¹ = -(k : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat, hsk]
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (((p ^ k : ℕ) : ℚ))⁻¹ + ∑ x ∈ (Finset.Icc c d).erase (p ^ k),
          ((x : ℕ) : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hs]
  rw [hsplit]
  by_cases hT : (Finset.Icc c d).erase (p ^ k) = ∅
  · rw [hT, Finset.sum_empty, add_zero]
    exact hvals
  · have hTne : ((Finset.Icc c d).erase (p ^ k)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hT
    have hrestgt : -(k : ℤ) <
        padicValRat p (∑ x ∈ (Finset.Icc c d).erase (p ^ k), ((x : ℕ) : ℚ)⁻¹) := by
      refine padicValRat_sum_gt (p := p) (M := k) hk (fun x hx => ?_)
      have hxmem : x ∈ Finset.Icc c d := Finset.mem_of_mem_erase hx
      have hxs : x ≠ p ^ k := (Finset.mem_erase.mp hx).1
      have hnotdvd : ¬ p ^ k ∣ x := fun hd => hxs (huniq x hxmem hd)
      have hx0 : 0 < x := by
        rw [Finset.mem_Icc] at hxmem
        omega
      have hvx : padicValNat p x < k := by
        by_contra hge
        push Not at hge
        exact hnotdvd ((padicValNat_dvd_iff_le hx0.ne').mpr hge)
      rw [padicValRat.inv, padicValRat.of_nat]
      omega
    have hqr : (((p ^ k : ℕ) : ℚ))⁻¹ +
        ∑ x ∈ (Finset.Icc c d).erase (p ^ k), ((x : ℕ) : ℚ)⁻¹ ≠ 0 := by
      have h1 : (0 : ℚ) < (((p ^ k : ℕ) : ℚ))⁻¹ := by
        have : (0 : ℚ) < (p ^ k : ℕ) := by exact_mod_cast hs_pos
        exact inv_pos.mpr this
      have h2 : (0 : ℚ) ≤ ∑ x ∈ (Finset.Icc c d).erase (p ^ k), ((x : ℕ) : ℚ)⁻¹ := by
        apply Finset.sum_nonneg
        intro x hx
        apply inv_nonneg.mpr
        have hxmem : x ∈ Finset.Icc c d := Finset.mem_of_mem_erase hx
        rw [Finset.mem_Icc] at hxmem
        have : (0 : ℚ) ≤ (x : ℕ) := by positivity
        exact this
      linarith
    have hq1 : (((p ^ k : ℕ) : ℚ))⁻¹ ≠ 0 := by
      have : (0 : ℚ) < (p ^ k : ℕ) := by exact_mod_cast hs_pos
      exact inv_ne_zero (by exact_mod_cast this.ne')
    have hq2 : (∑ x ∈ (Finset.Icc c d).erase (p ^ k), ((x : ℕ) : ℚ)⁻¹) ≠ 0 := by
      have hpos : 0 < ∑ x ∈ (Finset.Icc c d).erase (p ^ k), ((x : ℕ) : ℚ)⁻¹ := by
        apply Finset.sum_pos
        · intro x hx
          have hxmem : x ∈ Finset.Icc c d := Finset.mem_of_mem_erase hx
          rw [Finset.mem_Icc] at hxmem
          have hx1 : 1 ≤ x := by omega
          have : (0 : ℚ) < (x : ℕ) := by exact_mod_cast hx1
          exact inv_pos.mpr this
        · exact hTne
      exact ne_of_gt hpos
    have hlt : padicValRat p (((p ^ k : ℕ) : ℚ))⁻¹ <
        padicValRat p (∑ x ∈ (Finset.Icc c d).erase (p ^ k), ((x : ℕ) : ℚ)⁻¹) := by
      rw [hvals]
      exact hrestgt
    rw [padicValRat.add_eq_of_lt hqr hq1 hq2 hlt]
    exact hvals

/-- **Denominator form of the core computation**: the common denominator of the upper block has
`v_p = k`. -/
theorem padicValNat_den_sum_inv_of_unique_ppow {p k c d : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hc : 1 ≤ c) (hcd : c ≤ d) (hs : p ^ k ∈ Finset.Icc c d)
    (huniq : ∀ z ∈ Finset.Icc c d, p ^ k ∣ z → z = p ^ k) :
    padicValNat p (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den = k := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact padicValNat_den_of_val (p := p) _ k
    (padicValRat_sum_inv_eq_neg_of_unique hp hk hc hcd hs huniq)

/-! ## Brick A1: the upper block contains no prime power -/

/-- **A1 — `upper_block_no_primePower`.**  In a separated integral datum with `d - c + 1 < c`
(i.e. `2c > d + 1`, so `c > d/2`), the upper block `[c,d]` contains no prime power. -/
theorem upper_block_no_primePower (h : Sol a b c d N) (hc2 : d - c + 1 < c) :
    ¬ ∃ (p k s : ℕ), p.Prime ∧ 1 ≤ k ∧ s ∈ Finset.Icc c d ∧ s = p ^ k := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  rintro ⟨p, k, s, hp, hk, hs, hsk⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hsc : c ≤ s := (Finset.mem_Icc.mp hs).1
  have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2
  have hs_pos : 0 < s := by omega
  have hpk_pos : 0 < p ^ k := by rw [← hsk]; exact hs_pos
  -- `s ≥ c > d/2`
  have hd2c : d < 2 * c := by omega
  -- `s` is the unique multiple of `p^k` in `[c,d]`
  have huniq : ∀ z ∈ Finset.Icc c d, p ^ k ∣ z → z = s := by
    intro z hz hzdiv
    rw [Finset.mem_Icc] at hz
    obtain ⟨j, hj⟩ := hzdiv
    have hzpos : 0 < z := by omega
    have hjpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hj
        omega
      · exact h
    have hj1 : j = 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hjpos.ne') with h1 | h1
      · exact h1.symm
      · exfalso
        have hge : 2 * s ≤ z := by
          have hz' : z = s * j := by rw [hj, hsk]
          nlinarith
        omega
    rw [hj, hj1, Nat.mul_one]
    exact hsk.symm
  -- denominator equality transfers the `p`-level
  have hdenC : padicValNat p (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den = k :=
    padicValNat_den_sum_inv_of_unique_ppow (p := p) (k := k) hp hk (by omega) hcd
      (hsk ▸ hs) (fun z hz hd => hsk ▸ huniq z hz hd)
  have hdeneq := den_eq_of_sol a b c d N ⟨ha, hab, hbc, hcd, hsum⟩
  have hdenA : padicValNat p (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den = k := by
    rw [hdeneq]
    exact hdenC
  have hvalA : padicValRat p (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) = -(k : ℤ) :=
    padicValRat_eq_neg_of_den hp hk hdenA
  obtain ⟨x, hx, hxdvd⟩ :=
    exists_dvd_pow_of_padicValRat_sum_inv (p := p) (k := k) hp hk
      (fun i hi => by rw [Finset.mem_Icc] at hi; omega) hvalA
  rw [Finset.mem_Icc] at hx
  have hx0 : 0 < x := by omega
  have hle : p ^ k ≤ x := Nat.le_of_dvd hx0 hxdvd
  omega

/-- **Nagura at `c` puts the upper block in the top sixth: `5d < 6c`.**  Only the
prime-power-freeness of `[c,d]` (`upper_block_no_primePower`) and Nagura's `6/5` prime are used. -/
theorem d_lt_six_fifths_c (h : Sol a b c d N) (hc2 : d - c + 1 < c) (hc25 : 25 ≤ c)
    (hnag : ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x) : 5 * d < 6 * c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hqp, hqgt, hqle⟩ := hnag c hc25
  have hqc : c ≤ q := by omega
  have hqd : q ≤ d := by omega
  exact upper_block_no_primePower h hc2 ⟨q, 1, q, hqp, le_rfl, Finset.mem_Icc.mpr ⟨hqc, hqd⟩,
    (pow_one q).symm⟩

/-- **`5d < 12b` in the regime `c ≤ 2b`** — the usable replacement for `d < 2b` there. -/
theorem d_lt_twelve_fifths_b (h : Sol a b c d N) (hc2 : d - c + 1 < c) (hc25 : 25 ≤ c)
    (hc2b : c ≤ 2 * b)
    (hnag : ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x) :
    5 * d < 12 * b := by
  have h1 := d_lt_six_fifths_c h hc2 hc25 hnag
  omega

/-! ## Brick A2: structural consequences -/

/-- **No element of the upper block is prime.** -/
theorem upper_element_not_prime (h : Sol a b c d N) (hc2 : d - c + 1 < c) {m : ℕ}
    (hm : m ∈ Finset.Icc c d) : ¬ m.Prime := by
  intro hmp
  exact upper_block_no_primePower h hc2 ⟨m, 1, m, hmp, le_rfl, hm, (pow_one m).symm⟩

/-- **Every element `≥ 2` of the upper block is composite** (`¬ prime` and `2 ≤ m`); here we
record the two halves that matter: `2 ≤ m` and `¬ m.Prime`. -/
theorem upper_element_composite (h : Sol a b c d N) (hc2 : d - c + 1 < c) {m : ℕ}
    (hm : m ∈ Finset.Icc c d) : 2 ≤ m ∧ ¬ m.Prime := by
  obtain ⟨ha, hab, hbc, hcds, hsums⟩ := h
  have hcm : c ≤ m := (Finset.mem_Icc.mp hm).1
  exact ⟨by omega, upper_element_not_prime ⟨ha, hab, hbc, hcds, hsums⟩ hc2 hm⟩

/-- **Bertrand's prime in `(d/2, c)`.**  If `[c,d]` contains no prime and `2 ≤ c ≤ d`, then the
prime `q` with `d/2 < q ≤ d` satisfies `q < c`. -/
theorem exists_prime_between_half_and_c {c d : ℕ} (hc : 2 ≤ c) (hcd : c ≤ d)
    (hno : ∀ q : ℕ, q.Prime → q ∉ Finset.Icc c d) :
    ∃ q : ℕ, q.Prime ∧ d < 2 * q ∧ q < c := by
  have hd2 : d / 2 ≠ 0 := by omega
  obtain ⟨q, hqp, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) hd2
  have hq2 : d < 2 * q := by
    have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp hqgt
    rw [mul_comm]
    exact this
  have hqd : q ≤ d := by
    have h1 : 2 * (d / 2) ≤ d := by
      have := Nat.div_mul_le_self d 2
      rw [mul_comm]
      exact this
    omega
  have hqc : q < c := by
    by_contra hge
    push Not at hge
    exact hno q hqp (Finset.mem_Icc.mpr ⟨hge, hqd⟩)
  exact ⟨q, hqp, hq2, hqc⟩

/-- An integer `i > 0` at `2`-adic level exactly `t` factors as `i = 2^t · u` with `u` odd. -/
theorem exists_odd_div_pow_two {i t : ℕ} (hi : 0 < i) (h : padicValNat 2 i = t) :
    ∃ u : ℕ, Odd u ∧ i = 2 ^ t * u := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ t ∣ i := (padicValNat_dvd_iff_le hi.ne').mpr (le_of_eq h.symm)
  refine ⟨i / 2 ^ t, ?_, (Nat.mul_div_cancel' hdvd).symm⟩
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ t) with h0 | h1
  · exfalso
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
    have hi_eq : i = 2 ^ (t + 1) * m := by
      calc i = 2 ^ t * (i / 2 ^ t) := (Nat.mul_div_cancel' hdvd).symm
        _ = 2 ^ t * (2 * m) := by rw [hm]
        _ = 2 ^ (t + 1) * m := by rw [pow_succ]; ring
    have hle := (padicValNat_dvd_iff_le hi.ne').mp ⟨m, hi_eq⟩
    omega
  · exact h1

/-- **The upper top `2`-level element is `2^t · m` with `m` odd and `m ≥ 3`.**  In a `Pairing`
datum the upper top-level element `z ∈ [c,d]` cannot be a pure power of `2` (that would be a prime
power in `[c,d]`, excluded by A1). -/
theorem upper_top_two_level_ge_three (h : Sol a b c d N) (hp : Pairing a b c d)
    (hc2 : d - c + 1 < c) :
    ∃ t z m : ℕ, z ∈ Finset.Icc c d ∧ Odd m ∧ 3 ≤ m ∧ z = 2 ^ t * m ∧
      padicValNat 2 z = t := by
  obtain ⟨ha, hab, hbc, hcd, hsumW⟩ := h
  obtain ⟨t, y, z, ht, hy, hz, hyt, hzt, hmax⟩ := hp
  have hz0 : 0 < z := by
    rw [Finset.mem_Icc] at hz
    omega
  obtain ⟨m, hmodd, hzm⟩ := exists_odd_div_pow_two hz0 hzt
  have hm3 : 3 ≤ m := by
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hmodd.pos.ne') with h1 | h1
    · exfalso
      -- `z = 2^t` would be a prime power in `[c,d]`
      have hpp : ∃ (p k s : ℕ), p.Prime ∧ 1 ≤ k ∧ s ∈ Finset.Icc c d ∧ s = p ^ k :=
        ⟨2, t, z, Nat.prime_two, by omega, hz, by rw [hzm, ← h1, Nat.mul_one]⟩
      exact upper_block_no_primePower ⟨ha, hab, hbc, hcd, hsumW⟩ hc2 hpp
    · have hodd : Odd m := hmodd
      obtain ⟨j, hj⟩ := hodd
      omega
  exact ⟨t, z, m, hz, hmodd, hm3, hzm, hzt⟩

/-- **`3 · 2^t ≤ d`** in a `Pairing` datum with prime-power-free upper block. -/
theorem d_ge_three_mul_two_pow (h : Sol a b c d N) (hp : Pairing a b c d)
    (hc2 : d - c + 1 < c) : ∃ t : ℕ, 3 * 2 ^ t ≤ d := by
  obtain ⟨t, z, m, hz, hmodd, hm3, hzm, hzt⟩ := upper_top_two_level_ge_three h hp hc2
  have hzd : z ≤ d := (Finset.mem_Icc.mp hz).2
  refine ⟨t, ?_⟩
  calc 3 * 2 ^ t = 2 ^ t * 3 := by ring
    _ ≤ 2 ^ t * m := Nat.mul_le_mul_left _ hm3
    _ = z := hzm.symm
    _ ≤ d := hzd

/-! ## Brick A3 (partial): the quantitative dichotomy -/

/-- **`matched_square` consequence**: if `y` is the unique multiple of the prime `p` in `[c,d]`
and `p^2 ∣ p + y`, then `p · (p-1) ≤ y ≤ d`. -/
theorem d_ge_of_sq_dvd {p y c d : ℕ} (hp : p.Prime) (hy : y ∈ Finset.Icc c d) (hpy : p ∣ y)
    (hsq : p ^ 2 ∣ p + y) : p * (p - 1) ≤ d := by
  obtain ⟨m, hm⟩ := hpy
  have h' : p * p ∣ p * (m + 1) := by
    rw [pow_two] at hsq
    rw [hm] at hsq
    have heq : p * (m + 1) = p + p * m := by ring
    rwa [heq]
  have hpvd : p ∣ m + 1 :=
    (Nat.mul_dvd_mul_iff_left (by have := hp.two_le; omega)).mp h'
  obtain ⟨j, hj⟩ := hpvd
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with hh | hh
    · rw [hh, mul_zero] at hj; omega
    · exact hh
  have hmd : p * (p - 1) ≤ y := by
    rw [hm]
    have hle : p ≤ m + 1 := by rw [hj]; exact Nat.le_mul_of_pos_right p hj1
    have : p - 1 ≤ m := by omega
    exact Nat.mul_le_mul_left p this
  exact le_trans hmd (Finset.mem_Icc.mp hy).2

/-- **Two distinct multiples of `p` in `[c,d]` force `p ≤ d - c`.** -/
theorem two_multiples_gap {p r z c d : ℕ} (hp : p.Prime) (hr : r ∈ Finset.Icc c d)
    (hz : z ∈ Finset.Icc c d) (hpr : p ∣ r) (hpz : p ∣ z) (hne : r ≠ z) :
    p ≤ d - c := by
  rw [Finset.mem_Icc] at hr hz
  obtain ⟨i, hi⟩ := hpr
  obtain ⟨j, hj⟩ := hpz
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hij : i < j := by
      by_contra hle
      push Not at hle
      have : z ≤ r := by rw [hi, hj]; exact Nat.mul_le_mul_left p hle
      omega
    have hone : 1 ≤ j - i := by omega
    have hkey : p * (j - i) ≤ d - c := by
      have h1 : p * (j - i) = z - r := by
        rw [hj, hi, ← Nat.mul_sub_left_distrib]
      rw [h1]
      omega
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * (j - i) := Nat.mul_le_mul_left p hone
      _ ≤ d - c := hkey
  · have hji : j < i := by
      by_contra hle
      push Not at hle
      have : r ≤ z := by rw [hi, hj]; exact Nat.mul_le_mul_left p hle
      omega
    have hone : 1 ≤ i - j := by omega
    have hkey : p * (i - j) ≤ d - c := by
      have h1 : p * (i - j) = r - z := by
        rw [hj, hi, ← Nat.mul_sub_left_distrib]
      rw [h1]
      omega
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * (i - j) := Nat.mul_le_mul_left p hone
      _ ≤ d - c := hkey


/-- **`band_prime_covered` re-derived**: a band prime `p` (a prime `p` with `a ≤ p ≤ b < 2p`)
has a multiple in the upper block.  Indeed `p` is the unique multiple of `p` in `[a,b]`, so
`v_p(H(a,b)) = -1`, and denominator equality transfers this to `[c,d]`. -/
theorem exists_upper_multiple_of_band_prime (h : Sol a b c d N) {p : ℕ} (hp : p.Prime)
    (hap : a ≤ p) (hpb : p ≤ b) (hb2p : b < 2 * p) :
    ∃ y ∈ Finset.Icc c d, p ∣ y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  haveI : Fact p.Prime := ⟨hp⟩
  -- `p` is the unique multiple of `p` in `[a,b]`
  have huniqA : ∀ z ∈ Finset.Icc a b, p ^ 1 ∣ z → z = p ^ 1 := by
    intro z hz hd
    rw [Finset.mem_Icc] at hz
    rw [pow_one] at hd ⊢
    obtain ⟨j, hj⟩ := hd
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with hh | hh
      · rw [hh, mul_zero] at hj; omega
      · exact hh
    have hpj : p * j < p * 2 := by
      rw [← hj]
      omega
    have hlt : j < 2 := (Nat.mul_lt_mul_left (by have := hp.two_le; omega)).mp hpj
    have hj2 : j = 1 := by omega
    rw [hj, hj2, Nat.mul_one]
  have hvalA : padicValRat p (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) = -((1 : ℕ) : ℤ) :=
    padicValRat_sum_inv_eq_neg_of_unique hp le_rfl ha hab
      (by rw [pow_one, Finset.mem_Icc]; exact ⟨hap, hpb⟩) huniqA
  have hdenA : padicValNat p (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den = 1 :=
    padicValNat_den_of_val (p := p) _ 1 hvalA
  have hdeneq : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den
      = (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den :=
    den_eq_of_sol a b c d N ⟨ha, hab, hbc, hcd, hsum⟩
  rw [hdeneq] at hdenA
  have hvalC : padicValRat p (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = -((1 : ℕ) : ℤ) :=
    padicValRat_eq_neg_of_den hp le_rfl hdenA
  have hcov := exists_dvd_pow_of_padicValRat_sum_inv (p := p) (k := 1) hp le_rfl
    (fun i hi => by rw [Finset.mem_Icc] at hi; omega) hvalC
  obtain ⟨y, hy, hpy⟩ := hcov
  exact ⟨y, hy, by simpa using hpy⟩

/-- **The two-multiples branch is long**: two distinct multiples of a band prime `p` (`b < 2p`)
in `[c,d]` force the upper block to have length `> b/2`. -/
theorem L_gt_half_of_two_multiples {p b c d : ℕ} (hb2p : b < 2 * p) (hgap : p ≤ d - c) :
    b < 2 * (d - c + 1) := by omega

/-- **The unique-coverage branch dies once `d < 2b`.**  A band prime `p` (`p ≤ b < 2p`) whose
upper multiple `y` is unique forces `p·(p-1) ≤ d` (`d_ge_of_sq_dvd`, fed by `matched_square`);
with `d < 2b` this bounds `b ≤ 7`. -/
theorem unique_cover_imp_b_le_seven {p b d : ℕ} (hp : p.Prime) (hpb : p ≤ b)
    (hb2p : b < 2 * p) (hsq : p * (p - 1) ≤ d) (hd2b : d < 2 * b) : b ≤ 7 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ≤ 4 := by
    by_contra hcon
    push Not at hcon
    have h1 : p * (p - 1) ≤ 2 * b - 1 := by omega
    have h2 : 2 * b ≤ 4 * p - 1 := by omega
    have h3 : 4 * p ≤ p * (p - 1) := by
      have h4 : 4 ≤ p - 1 := by omega
      calc 4 * p = p * 4 := by ring
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p h4
    omega
  omega



/-- **Conditional branch kill (the A3 assembly).**  Assume the angle-B brick `d < 2b`, `b ≥ 8`, and
the `matched_square` phenomenon (already proved in `proofs/E288_R3H2R2.lean`; stated here as a
hypothesis so this file stays `sorry`-free): a *uniquely* covered band prime satisfies
`p^2 ∣ p + y`.  Then every band prime `p` forces the upper block to be long: `b < 2·L`.

Both branches are counted: uniqueness gives `p(p-1) ≤ d` and dies against `d < 2b`, `b ≥ 8`
(`unique_cover_imp_b_le_seven`); two multiples give `p ≤ d - c` (`two_multiples_gap`) and
`p > b/2` (`L_gt_half_of_two_multiples`).

The residual input needed to finish the band-prime case is a prime-power-gap statement: with
`L > b/2` and `d < 2b` we have `L > d/4` and `c > d/2`, so "every interval of length `> x/4`
inside `(x/2, x]` contains a prime" (equivalently a prime in `(x, 5x/4)`) contradicts A1.  Nagura's
theorem gives the stronger `(x, 6x/5)` for `x ≥ 25`; neither is in Mathlib (only Bertrand). -/
theorem band_prime_forces_long_upper (h : Sol a b c d N) (hc2 : d - c + 1 < c)
    (hd2b : d < 2 * b) (hb8 : 8 ≤ b) {p : ℕ} (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b)
    (hb2p : b < 2 * p)
    (hmatch : ∀ y ∈ Finset.Icc c d, p ∣ y → (∀ z ∈ Finset.Icc c d, p ∣ z → z = y) →
      p ^ 2 ∣ p + y) :
    b < 2 * (d - c + 1) := by
  obtain ⟨y, hy, hpy⟩ := exists_upper_multiple_of_band_prime h hp hap hpb hb2p
  by_cases huniq : ∀ z ∈ Finset.Icc c d, p ∣ z → z = y
  · have hsq := hmatch y hy hpy huniq
    have hge := d_ge_of_sq_dvd hp hy hpy hsq
    have hle := unique_cover_imp_b_le_seven hp hpb hb2p hge hd2b
    omega
  · push Not at huniq
    obtain ⟨z, hz, hpz, hne⟩ := huniq
    have hgap := two_multiples_gap hp hy hz hpy hpz (Ne.symm hne)
    exact L_gt_half_of_two_multiples hb2p hgap



/-- **Unique `p`-adic level with an arbitrary distinguished element.**  If `z ∈ [c,d]` has
`v_p(z) = e ≥ 1` and every *other* element of `[c,d]` has `v_p < e`, then
`v_p(Σ_{x∈[c,d]} 1/x) = -e`.  (Generalises `padicValRat_sum_inv_eq_neg_of_unique`, which is the
case `z = p^e`.) -/
theorem padicValRat_sum_inv_eq_neg_of_unique_val {p e c d z : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hc : 1 ≤ c) (hcd : c ≤ d) (hzmem : z ∈ Finset.Icc c d) (hval : padicValNat p z = e)
    (huniq : ∀ x ∈ Finset.Icc c d, x ≠ z → padicValNat p x < e) :
    padicValRat p (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = -(e : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz0 : z ≠ 0 := by
    rw [Finset.mem_Icc] at hzmem
    omega
  have hvals : padicValRat p (((z : ℕ) : ℚ))⁻¹ = -(e : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat, hval]
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((z : ℕ) : ℚ)⁻¹ + ∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hzmem]
  rw [hsplit]
  by_cases hT : (Finset.Icc c d).erase z = ∅
  · rw [hT, Finset.sum_empty, add_zero]; exact hvals
  · have hrestgt : -(e : ℤ) <
        padicValRat p (∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹) := by
      refine padicValRat_sum_gt (p := p) (M := e) he (fun x hx => ?_)
      have hxmem : x ∈ Finset.Icc c d := Finset.mem_of_mem_erase hx
      have hxs : x ≠ z := (Finset.mem_erase.mp hx).1
      have hlt := huniq x hxmem hxs
      rw [padicValRat.inv, padicValRat.of_nat]
      omega
    have hne0 : ((z : ℕ) : ℚ)⁻¹ + ∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹ ≠ 0 := by
      have h1 : (0 : ℚ) < ((z : ℕ) : ℚ)⁻¹ := by
        have : (0 : ℚ) < (z : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz0
        exact inv_pos.mpr this
      have h2 : (0 : ℚ) ≤ ∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹ := by
        apply Finset.sum_nonneg
        intro x hx
        exact inv_nonneg.mpr (Nat.cast_nonneg x)
      linarith
    have hTne : ((Finset.Icc c d).erase z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    have hq2 : (∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹) ≠ 0 := by
      have hpos : 0 < ∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹ := by
        apply Finset.sum_pos
        · intro x hx
          have hxmem : x ∈ Finset.Icc c d := Finset.mem_of_mem_erase hx
          rw [Finset.mem_Icc] at hxmem
          have hx1 : 1 ≤ x := by omega
          have : (0 : ℚ) < (x : ℕ) := by exact_mod_cast hx1
          exact inv_pos.mpr this
        · exact hTne
      exact ne_of_gt hpos
    have hq1 : ((z : ℕ) : ℚ)⁻¹ ≠ 0 := by
      have : (0 : ℚ) < (z : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz0
      exact inv_ne_zero (by exact_mod_cast this.ne')
    have hlt : padicValRat p (((z : ℕ) : ℚ)⁻¹) <
        padicValRat p (∑ x ∈ (Finset.Icc c d).erase z, ((x : ℕ) : ℚ)⁻¹) := by
      rw [hvals]; exact hrestgt
    rw [padicValRat.add_eq_of_lt hne0 hq1 hq2 hlt]
    exact hvals

/-- **Every big prime-power factor of an upper-block element is at most `b`.**  If `z ∈ [c,d]` has
`v_p(z) = e ≥ 1` and `p^e > d - c`, then `z` is the unique multiple of `p^e` in `[c,d]`, so
`v_p(den H(c,d)) = e`; by `den_eq_of_sol` also `v_p(den H(a,b)) = e`, hence `v_p(H(a,b)) = -e`, hence
some `x ∈ [a,b]` is divisible by `p^e`, hence `p^e ≤ b`. -/
theorem upper_ppow_factor_le (h : Sol a b c d N) (hc2 : d - c + 1 < c)
    {p e z : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hzmem : z ∈ Finset.Icc c d)
    (hval : padicValNat p z = e) (hbig : d - c < p ^ e) : p ^ e ≤ b := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  haveI : Fact p.Prime := ⟨hp⟩
  have hz0 : z ≠ 0 := by rw [Finset.mem_Icc] at hzmem; omega
  have hze : p ^ e ∣ z := (padicValNat_dvd_iff_le hz0).mpr (le_of_eq hval.symm)
  have huniq_val : ∀ x ∈ Finset.Icc c d, x ≠ z → padicValNat p x < e := by
    intro x hx hne
    by_contra hge
    push Not at hge
    have hx0 : x ≠ 0 := by rw [Finset.mem_Icc] at hx; omega
    have hxe : p ^ e ∣ x := (padicValNat_dvd_iff_le hx0).mpr hge
    obtain ⟨i, hi⟩ := hxe
    obtain ⟨j, hj⟩ := hze
    rw [Finset.mem_Icc] at hx hzmem
    have hp1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, mul_zero] at hi; omega
      · exact h
    have hij : i ≠ j := by
      intro hh
      exact hne (by rw [hi, hj, hh])
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have hpx : x + p ^ e ≤ z := by
        rw [hi, hj]
        have : i + 1 ≤ j := by omega
        calc p ^ e * i + p ^ e = p ^ e * (i + 1) := by ring
          _ ≤ p ^ e * j := Nat.mul_le_mul_left _ this
      have hd : z - x ≤ d - c := by omega
      omega
    · have hpx : z + p ^ e ≤ x := by
        rw [hi, hj]
        have : j + 1 ≤ i := by omega
        calc p ^ e * j + p ^ e = p ^ e * (j + 1) := by ring
          _ ≤ p ^ e * i := Nat.mul_le_mul_left _ this
      have hd : x - z ≤ d - c := by omega
      omega
  have hvalC := padicValRat_sum_inv_eq_neg_of_unique_val hp he (by omega) hcd hzmem hval huniq_val
  have hdenC : padicValNat p (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den = e :=
    padicValNat_den_of_val (p := p) _ e hvalC
  have hdeneq : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den
      = (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den :=
    den_eq_of_sol a b c d N ⟨ha, hab, hbc, hcd, hsum⟩
  rw [← hdeneq] at hdenC
  have hvalA := padicValRat_eq_neg_of_den hp he hdenC
  obtain ⟨x, hx, hdx⟩ := exists_dvd_pow_of_padicValRat_sum_inv hp he
    (fun i hi => by rw [Finset.mem_Icc] at hi; omega) hvalA
  rw [Finset.mem_Icc] at hx
  exact le_trans (Nat.le_of_dvd (by omega) hdx) hx.2

/- ## The band-prime mod-`p` killer (`band_prime_contra`) -/

/-- **`v_p` of a scaled unit term**: if `p ∤ r` and `p ∤ x` then `v_p(r · x⁻¹) = 0`. -/
lemma val_unit_mul_inv {p r x : ℕ} (hp : p.Prime) (hr0 : r ≠ 0) (hr : padicValNat p r = 0)
    (hx0 : x ≠ 0) (hx : padicValNat p x = 0) :
    padicValRat p ((r : ℚ) * (((x : ℕ) : ℚ))⁻¹) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : ((r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hr0
  have h2 : (((x : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast hx0
  rw [padicValRat.mul h1 (inv_ne_zero h2), padicValRat.inv, padicValRat.of_nat,
    padicValRat.of_nat, hr, hx]
  norm_num

/-- **A band prime cannot occur at all.**  If `p` is a prime with `a ≤ p ≤ b < 2p`, `7 ≤ p ≠ 11`
and `d < 4p`, then no `Sol` exists.

Proof: `q := den H(a,b) = den H(c,d)` has `v_p(q) = 1`, so `q = p·r` with `p ∤ r`.  The `p`-multiples
in `[c,d]` are among `{2p,3p}` (any multiple is `p·m` with `m < 2b/p < 4`, and `m = 1` would put the
prime power `p` in `[c,d]`, banned by `upper_block_no_primePower`).  If the cover is unique, the
matched-square conclusion `p² ∣ p + y` gives `d ≥ p(p-1)`, contradicting `unique_cover_imp_b_le_seven`;
so `{2p, 3p} ⊆ [c,d]`.  Scaling the defining identity by `q` gives
`q·N = r + p·S_L + r/2 + r/3 + p·S_U = 11r/6 + p·(S_L + S_U)`, where `S_L`, `S_U` are sums of unit
terms: `v_p(S_L), v_p(S_U) ≥ 0`.  Hence `v_p(q·N) = 1 + v_p(N) ≥ 1` while
`v_p(11r/6) = 0` (`p ∤ 11`, `p ∤ 6`, `p ∤ r`) forces `v_p(q·N − 11r/6) = 0`.  Contradiction. -/
theorem band_prime_contra (h : Sol a b c d N) (hc2 : d - c + 1 < c) {p : ℕ} (hd4p : d < 4 * p)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hp11 : p ≠ 11) (hpa : a ≤ p) (hpb : p ≤ b)
    (hb2p : b < 2 * p) (hb8 : 8 ≤ b)
    (hmatch : ∀ y ∈ Finset.Icc c d, p ∣ y → (∀ z ∈ Finset.Icc c d, p ∣ z → z = y) →
      p ^ 2 ∣ p + y) : False := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp6 : padicValNat p 6 = 0 := by
    by_contra hne
    have h1 : 0 < padicValNat p 6 := Nat.pos_of_ne_zero hne
    have hd : p ∣ 6 := dvd_of_one_le_padicValNat (p := p) (n := 6) h1
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hp11' : padicValNat p 11 = 0 := by
    by_contra hne
    have h11' : 0 < padicValNat p 11 := Nat.pos_of_ne_zero hne
    have hd : p ∣ 11 := dvd_of_one_le_padicValNat (p := p) (n := 11) h11'
    obtain ⟨kk, hkk⟩ := hd
    have hkk1 : kk ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [hkk, hp7, hcon]
    have hkk0 : kk ≠ 0 := by rintro rfl; rw [mul_zero] at hkk; omega
    have : kk = 1 := by omega
    rw [this, Nat.mul_one] at hkk
    exact hp11 hkk.symm
  -- the unique multiple of `p` in `[a,b]` is `p` itself
  have hpun : ∀ z ∈ Finset.Icc a b, p ^ 1 ∣ z → z = p ^ 1 := by
    intro z hz hd
    rw [Finset.mem_Icc] at hz
    rw [pow_one] at hd ⊢
    obtain ⟨j, hj⟩ := hd
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with hh | hh
      · rw [hh, mul_zero] at hj; omega
      · exact hh
    have hpj : p * j < p * 2 := by rw [← hj]; nlinarith [hb2p]
    have hlt : j < 2 := (Nat.mul_lt_mul_left (by omega)).mp hpj
    have hj2 : j = 1 := by omega
    rw [hj, hj2, Nat.mul_one]
  have hpab : p ∈ Finset.Icc a b := by
    rw [Finset.mem_Icc]; exact ⟨hpa, hpb⟩
  have hpab' : p ^ 1 ∈ Finset.Icc a b := by rw [pow_one]; exact hpab
  have hA1 : ¬ ∃ (p' k s : ℕ), p'.Prime ∧ 1 ≤ k ∧ s ∈ Finset.Icc c d ∧ s = p' ^ k :=
    upper_block_no_primePower ⟨ha, hab, hbc, hcd, hsum⟩ hc2
  obtain ⟨y₀, hy₀mem, hy₀dvd⟩ :=
    exists_upper_multiple_of_band_prime ⟨ha, hab, hbc, hcd, hsum⟩ hp hpa hpb hb2p
  by_cases huniq : ∀ z ∈ Finset.Icc c d, p ∣ z → z = y₀
  · have hsq : p ^ 2 ∣ p + y₀ := hmatch y₀ hy₀mem hy₀dvd huniq
    have hle := d_ge_of_sq_dvd hp hy₀mem hy₀dvd hsq
    have h6 : 6 * p ≤ p * (p - 1) := by
      calc 6 * p = p * 6 := by ring
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
    omega
  push Not at huniq
  obtain ⟨y₁, hy₁mem, hy₁dvd, hy₁ne⟩ := huniq
  -- every `p`-multiple in `[c,d]` is `2p` or `3p`
  have hfour : ∀ z ∈ Finset.Icc c d, p ∣ z → z = 2 * p ∨ z = 3 * p := by
    intro z hzmem hdz
    have hzcd : c ≤ z ∧ z ≤ d := Finset.mem_Icc.mp hzmem
    obtain ⟨m, hm⟩ := hdz
    have hz0 : z ≠ 0 := by omega
    have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hz0 hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [Nat.mul_one] at hm
      exact hA1 ⟨p, 1, p, hp, le_rfl, hm ▸ hzmem, by rw [pow_one]⟩
    have h1 : p * m ≤ d := by omega
    have h2 : p * m < p * 4 := by nlinarith [h1, hd4p]
    have h3 : m < 4 := (Nat.mul_lt_mul_left hp.pos).mp h2
    have hm23 : m = 2 ∨ m = 3 := by omega
    rcases hm23 with hh | hh
    · left; rw [hm, hh]; ring
    · right; rw [hm, hh]; ring
  have hy₀' : y₀ = 2 * p ∨ y₀ = 3 * p := hfour y₀ hy₀mem hy₀dvd
  have hy₁' : y₁ = 2 * p ∨ y₁ = 3 * p := hfour y₁ hy₁mem hy₁dvd
  have h2p : 2 * p ∈ Finset.Icc c d := by
    rcases hy₀' with hh | hh
    · rw [← hh]; exact hy₀mem
    · rcases hy₁' with h2 | h2
      · rw [← h2]; exact hy₁mem
      · exact absurd (by rw [hh, h2] : y₁ = y₀) hy₁ne
  have h3p : 3 * p ∈ Finset.Icc c d := by
    rcases hy₀' with hh | hh
    · rcases hy₁' with h2 | h2
      · exact absurd (by rw [hh, h2] : y₁ = y₀) hy₁ne
      · rw [← h2]; exact hy₁mem
    · rw [← hh]; exact hy₀mem
  have hne23 : (3 * p) ≠ (2 * p) := by omega
  -- the common denominator and `q = p · r`
  have hdeneq := den_eq_of_sol a b c d N ⟨ha, hab, hbc, hcd, hsum⟩
  have hvalL : padicValRat p (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) = -((1 : ℕ) : ℤ) :=
    padicValRat_sum_inv_eq_neg_of_unique (p := p) (k := 1) hp le_rfl ha hab hpab' hpun
  have hdenval : padicValNat p (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den = 1 :=
    padicValNat_den_sum_inv_of_unique_ppow (p := p) (k := 1) hp le_rfl ha hab hpab' hpun
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := ⟨_, rfl⟩
  have hDval : padicValNat p D = 1 := by rw [hD]; exact hdenval
  have hD0 : D ≠ 0 := by rintro rfl; rw [padicValNat.zero] at hDval; omega
  have hpdvd : p ∣ D := dvd_of_one_le_padicValNat (p := p) (by omega : 1 ≤ padicValNat p D)
  obtain ⟨r, hr⟩ := hpdvd
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hD0 hr
  have hrq0 : ((r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hr0
  have hvpp : padicValNat p p = 1 := by simpa using padicValNat.prime_pow (p := p) 1
  have hvalr : padicValNat p r = 0 := by
    have hmul := padicValNat.mul (p := p) (a := p) (b := r) hp.ne_zero hr0
    rw [← hr, hDval, hvpp] at hmul
    omega
  have hqval : padicValRat p ((D : ℕ) : ℚ) = 1 := by
    rw [padicValRat.of_nat, hDval]; norm_num
  have hqvalp : padicValRat p ((p : ℕ) : ℚ) = 1 := by
    rw [padicValRat.of_nat, hvpp]; norm_num
  have hDq0 : ((D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD0
  have hpne : ((p : ℚ)) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨SL, hSLdef⟩ :
      ∃ S : ℚ, S = ∑ x ∈ (Finset.Icc a b).erase p, (r : ℚ) * (((x : ℕ) : ℚ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨SU, hSUdef⟩ :
      ∃ S : ℚ, S = ∑ x ∈ ((Finset.Icc c d).erase (2 * p)).erase (3 * p),
        (r : ℚ) * (((x : ℕ) : ℚ))⁻¹ := ⟨_, rfl⟩
  -- scaling the lower block by `q`
  have hlow : ((D : ℕ) : ℚ) * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = (r : ℚ) + (p : ℚ) * SL := by
    rw [Finset.mul_sum,
      ← Finset.add_sum_erase (s := Finset.Icc a b)
        (f := fun x => ((D : ℕ) : ℚ) * (((x : ℕ) : ℚ))⁻¹) (a := p) hpab, hSLdef]
    have hfac : (∑ x ∈ (Finset.Icc a b).erase p, ((D : ℕ) : ℚ) * (((x : ℕ) : ℚ))⁻¹)
        = (p : ℚ) * (∑ x ∈ (Finset.Icc a b).erase p, (r : ℚ) * (((x : ℕ) : ℚ))⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by rw [hr]; push_cast; ring)
    have hpterm : ((D : ℕ) : ℚ) * (((p : ℕ) : ℚ))⁻¹ = (r : ℚ) := by
      rw [hr]; push_cast; field_simp
    rw [hfac, hpterm]
  -- scaling the upper block by `q`
  have hup : ((D : ℕ) : ℚ) * (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((r : ℚ) / 2 + (r : ℚ) / 3) + (p : ℚ) * SU := by
    rw [Finset.mul_sum,
      ← Finset.add_sum_erase (s := Finset.Icc c d)
        (f := fun x => ((D : ℕ) : ℚ) * (((x : ℕ) : ℚ))⁻¹) (a := 2 * p) h2p,
      ← Finset.add_sum_erase (s := (Finset.Icc c d).erase (2 * p))
        (f := fun x => ((D : ℕ) : ℚ) * (((x : ℕ) : ℚ))⁻¹) (a := 3 * p)
        (Finset.mem_erase.mpr ⟨hne23, h3p⟩), hSUdef]
    have hfac : (∑ x ∈ ((Finset.Icc c d).erase (2 * p)).erase (3 * p),
          ((D : ℕ) : ℚ) * (((x : ℕ) : ℚ))⁻¹)
        = (p : ℚ) * (∑ x ∈ ((Finset.Icc c d).erase (2 * p)).erase (3 * p),
            (r : ℚ) * (((x : ℕ) : ℚ))⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by rw [hr]; push_cast; ring)
    have hp2t : ((D : ℕ) : ℚ) * (((2 * p : ℕ) : ℚ))⁻¹ = (r : ℚ) / 2 := by
      rw [hr]; push_cast; field_simp
    have hp3t : ((D : ℕ) : ℚ) * (((3 * p : ℕ) : ℚ))⁻¹ = (r : ℚ) / 3 := by
      rw [hr]; push_cast; field_simp
    rw [hfac, hp2t, hp3t]
    ring
  -- both scaled tails are `p`-adic units
  have hSL : -(1 : ℤ) < padicValRat p SL := by
    rw [hSLdef]
    refine padicValRat_sum_gt (p := p) (M := 1) le_rfl (fun x hx => ?_)
    have hxmem : x ∈ Finset.Icc a b := Finset.mem_of_mem_erase hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
    have hxa : a ≤ x := (Finset.mem_Icc.mp hxmem).1
    have hx0 : x ≠ 0 := by omega
    have hxval : padicValNat p x = 0 := by
      by_contra hne
      push Not at hne
      have hd : p ^ 1 ∣ x := (padicValNat_dvd_iff_le (p := p) (a := x) hx0).mpr (by omega)
      exact hxp (by simpa using hpun x hxmem hd)
    rw [val_unit_mul_inv hp hr0 hvalr hx0 hxval]
    norm_num
  have hSU : -(1 : ℤ) < padicValRat p SU := by
    rw [hSUdef]
    refine padicValRat_sum_gt (p := p) (M := 1) le_rfl (fun x hx => ?_)
    have hxmem : x ∈ Finset.Icc c d := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxp2 : x ≠ 2 * p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
    have hxp3 : x ≠ 3 * p := (Finset.mem_erase.mp hx).1
    have hxc : c ≤ x := (Finset.mem_Icc.mp hxmem).1
    have hx0 : x ≠ 0 := by omega
    have hxval : padicValNat p x = 0 := by
      by_contra hne
      push Not at hne
      have hd : p ^ 1 ∣ x := (padicValNat_dvd_iff_le (p := p) (a := x) hx0).mpr (by omega)
      rcases hfour x hxmem (by simpa using hd) with hh | hh
      · exact hxp2 hh
      · exact hxp3 hh
    rw [val_unit_mul_inv hp hr0 hvalr hx0 hxval]
    norm_num
  have hSLge : (0 : ℤ) ≤ padicValRat p SL := by omega
  have hSUge : (0 : ℤ) ≤ padicValRat p SU := by omega
  -- positivity of the two blocks, hence `N ≠ 0`
  have hposl : (0 : ℚ) < ∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_pos
    · intro x hx
      have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
      exact inv_pos.mpr (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))
    · exact ⟨a, by rw [Finset.mem_Icc]; exact ⟨le_rfl, hab⟩⟩
  have hposu : (0 : ℚ) < ∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_pos
    · intro x hx
      have hx1 : 1 ≤ x := le_trans (by omega : 1 ≤ c) (Finset.mem_Icc.mp hx).1
      exact inv_pos.mpr (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))
    · exact ⟨c, by rw [Finset.mem_Icc]; exact ⟨le_rfl, hcd⟩⟩
  have hN0 : ((N : ℕ) : ℚ) ≠ 0 := by
    intro hN
    rw [hN] at hsum
    linarith
  -- the key identity
  have hkey : ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) - (11 : ℚ) * (r : ℚ) / 6
      = (p : ℚ) * (SL + SU) := by
    have h1 : ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ)
        = ((r : ℚ) + (p : ℚ) * SL) + ((r : ℚ) / 2 + (r : ℚ) / 3 + (p : ℚ) * SU) := by
      rw [← hsum, mul_add, hlow, hup]
    rw [h1]; ring
  have hNge : (0 : ℤ) ≤ padicValRat p ((N : ℕ) : ℚ) := by
    rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
  have hqNval : padicValRat p (((D : ℕ) : ℚ) * ((N : ℕ) : ℚ))
      = 1 + padicValRat p ((N : ℕ) : ℚ) := by
    rw [padicValRat.mul hDq0 hN0, hqval]
  have hqN : (1 : ℤ) ≤ padicValRat p (((D : ℕ) : ℚ) * ((N : ℕ) : ℚ)) := by
    rw [hqNval]; linarith
  have hv11r : padicValRat p ((11 : ℚ) * (r : ℚ) / 6) = 0 := by
    have h11 : ((11 : ℚ)) ≠ 0 := by norm_num
    have h6 : ((6 : ℚ)) ≠ 0 := by norm_num
    have hstep : padicValRat p ((11 : ℚ) * (r : ℚ) / 6)
        = padicValRat p (((11 : ℕ) : ℚ)) + padicValRat p ((r : ℕ) : ℚ)
          - padicValRat p (((6 : ℕ) : ℚ)) := by
      rw [div_eq_mul_inv, padicValRat.mul (mul_ne_zero h11 hrq0) (inv_ne_zero h6),
        padicValRat.mul h11 hrq0, padicValRat.inv]
      ring
    rw [hstep, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat, hp11', hvalr, hp6]
    norm_num
  by_cases hzero : SL + SU = 0
  · have heq : ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) = (11 : ℚ) * (r : ℚ) / 6 := by
      have hh := hkey
      rw [hzero, mul_zero] at hh
      linarith
    rw [heq, hv11r] at hqN
    omega
  · have hpT : (1 : ℤ) ≤ padicValRat p ((p : ℚ) * (SL + SU)) := by
      rw [padicValRat.mul hpne hzero, hqvalp]
      have hmin := padicValRat.min_le_padicValRat_add (p := p) hzero
      have : (0 : ℤ) ≤ padicValRat p (SL + SU) := le_trans (le_min hSLge hSUge) hmin
      linarith
    have hE1 : (1 : ℤ) ≤ padicValRat p
        (((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) - (11 : ℚ) * (r : ℚ) / 6) := by
      rw [hkey]; exact hpT
    have hE0 : padicValRat p (((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) - (11 : ℚ) * (r : ℚ) / 6) = 0 := by
      have hneg0 : -((11 : ℚ) * (r : ℚ) / 6) ≠ 0 := by
        have h1 : (11 : ℚ) * (r : ℚ) / 6 ≠ 0 :=
          div_ne_zero (mul_ne_zero (by norm_num) hrq0) (by norm_num)
        simpa using h1
      have hne' : (-((11 : ℚ) * (r : ℚ) / 6)) + ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) ≠ 0 := by
        intro hh
        have h1 : ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) - (11 : ℚ) * (r : ℚ) / 6 = 0 := by linarith
        rw [h1, padicValRat.zero] at hE1
        omega
      have hqNnz : ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) ≠ 0 := mul_ne_zero hDq0 hN0
      have hlt2 : padicValRat p (-((11 : ℚ) * (r : ℚ) / 6))
          < padicValRat p (((D : ℕ) : ℚ) * ((N : ℕ) : ℚ)) := by
        rw [padicValRat.neg, hv11r]
        rw [hqNval]; linarith
      have key : ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) - (11 : ℚ) * (r : ℚ) / 6
          = -((11 : ℚ) * (r : ℚ) / 6) + ((D : ℕ) : ℚ) * ((N : ℕ) : ℚ) := by
        ring
      rw [key, padicValRat.add_eq_of_lt hne' hneg0 hqNnz hlt2,
        padicValRat.neg, hv11r]
    omega

/-- **Band primes are `11` or at most `5`** (for `b ≥ 8`, `d < 4p`). -/
theorem at_most_one_band_prime {p : ℕ} (h : Sol a b c d N) (hc2 : d - c + 1 < c)
    (hd4p : d < 4 * p) (hb8 : 8 ≤ b) (hmatch : ∀ y ∈ Finset.Icc c d, p ∣ y →
      (∀ z ∈ Finset.Icc c d, p ∣ z → z = y) → p ^ 2 ∣ p + y)
    (hp : p.Prime) (hpa : a ≤ p) (hpb : p ≤ b) (hb2p : b < 2 * p) : p = 11 ∨ p ≤ 5 := by
  rcases Nat.lt_or_ge p 7 with hlt | hge
  · right
    rcases Nat.lt_or_ge p 6 with h6 | h6
    · omega
    · have hpe : p = 6 := by omega
      rw [hpe] at hp
      norm_num at hp
  · left
    by_contra hne
    exact band_prime_contra h hc2 hd4p hp hge hne hpa hpb hb2p hb8 hmatch


end OMA.E288R3H2A
namespace OMA.E288R3H2D

/-! ## Definitions (verbatim from the main file) -/

/-- A separated two-block integral solution, verbatim the hypothesis tuple of `H2` minus the
redundant `d - c + 1 < c` (which `Erdos288.NL5.upper_start` derives from the rest). -/
private def Sol (a b c d N : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)

/-- The union of the two blocks (the "window" carrying all terms of a separated solution). -/
private def W (a b c d : ℕ) : Finset ℕ := Finset.Icc a b ∪ Finset.Icc c d

/-- The 2-adic pairing datum (PROVED in the main file as `two_adic_pairing`; kept in the
statement of the widened `stormer_count` only for drop-in compatibility — no rung uses it). -/
private def Pairing (a b c d : ℕ) : Prop :=
  ∃ t y z : ℕ, 0 < t ∧ y ∈ Finset.Icc a b ∧ z ∈ Finset.Icc c d ∧
    padicValNat 2 y = t ∧ padicValNat 2 z = t ∧
    ∀ w ∈ W a b c d, padicValNat 2 w ≤ t

variable {a b c d N : ℕ}

/-! ## Copied machinery (sorry-free in the main file) -/

lemma sum_blocks_eq_sum_W (h : Sol a b c d N) :
    ∑ y ∈ W a b c d, ((y : ℚ))⁻¹ = ((N : ℕ) : ℚ) := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_Icc] at hy1 hy2
    omega
  rw [W, Finset.sum_union hdisj]
  exact hsum

lemma one_div_pos_of_mem_W (h : Sol a b c d N) {y : ℕ} (hy : y ∈ W a b c d) :
    (0 : ℚ) < ((y : ℚ))⁻¹ := by
  obtain ⟨ha, hab, hbc, hcd, -⟩ := h
  rw [W, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hy
  have hy1 : 1 ≤ y := by rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have hyq : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy1
  exact inv_pos.mpr hyq

lemma pval_inv {p : ℕ} [Fact p.Prime] (y : ℕ) :
    padicValRat p (((y : ℚ))⁻¹) = -(padicValNat p y : ℤ) := by
  rw [padicValRat.inv, padicValRat.of_nat]

theorem unique_pval_max_contra {p : ℕ} (hp : p.Prime) (h : Sol a b c d N) {x : ℕ}
    (hx : x ∈ W a b c d) (hx0 : 1 ≤ padicValNat p x)
    (hmax : ∀ y ∈ W a b c d, y ≠ x → padicValNat p y < padicValNat p x) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  have hpos : ∀ y ∈ W a b c d, (0 : ℚ) < ((y : ℚ))⁻¹ :=
    fun y hy => one_div_pos_of_mem_W ⟨ha, hab, hbc, hcd, hsum⟩ hy
  have hmin : ∀ y ∈ W a b c d, y ≠ x → padicValRat p (((x : ℚ))⁻¹) < padicValRat p (((y : ℚ))⁻¹) := by
    intro y hy hyx
    rw [pval_inv (p := p) x, pval_inv (p := p) y]
    have := hmax y hy hyx
    omega
  have hval := Erdos288NL2.padicValRat_sum_of_unique_min (p := p) hx hpos hmin
  have hsumW := sum_blocks_eq_sum_W ⟨ha, hab, hbc, hcd, hsum⟩
  have hN : (0 : ℤ) ≤ padicValRat p ((N : ℕ) : ℚ) := by
    rw [padicValRat.of_nat]
    exact Int.natCast_nonneg _
  rw [hsumW] at hval
  rw [pval_inv (p := p) x] at hval
  have hx0z : (1 : ℤ) ≤ (padicValNat p x : ℤ) := by exact_mod_cast hx0
  omega

/-- **Covering of the lower band by the upper block.** -/
theorem band_prime_covered {p : ℕ} (hp : p.Prime) (h : Sol a b c d N)
    (hpa : a ≤ p) (hpb : p ≤ b) (hp2 : b < 2 * p) :
    ∃ y ∈ Finset.Icc c d, p ∣ y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  by_contra hcon
  push Not at hcon
  have hpW : p ∈ W a b c d := by
    rw [W]; exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpa, hpb⟩)
  have huniq : ∀ y ∈ W a b c d, y ≠ p → ¬ p ∣ y := by
    intro y hyW hyp hpy
    rw [W, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hyW
    rcases hyW with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · obtain ⟨m, rfl⟩ := hpy
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hh | hh
        · rw [hh, mul_zero] at hyp hy1
          omega
        · exact hh
      have hm2 : m < 2 := by
        have hlt : p * m < p * 2 := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hm1 : m = 1 := by omega
      rw [hm1] at hyp
      exact hyp (Nat.mul_one p)
    · have hycd : y ∈ Finset.Icc c d := by
        rw [Finset.mem_Icc]; exact ⟨hy1, hy2⟩
      exact hcon y hycd hpy
  have hstrict : ∀ y ∈ W a b c d, y ≠ p → padicValNat p y < padicValNat p p := by
    intro y hyW hyp
    have h0 := huniq y hyW hyp
    have hy0 : y ≠ 0 := by
      rw [W, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hyW
      rcases hyW with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 : padicValNat p y = 0 := padicValNat.eq_zero_of_not_dvd h0
    have h2 : padicValNat p p = 1 := padicValNat_self
    omega
  have hp1 : 1 ≤ padicValNat p p := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_self]
  exact unique_pval_max_contra hp ⟨ha, hab, hbc, hcd, hsum⟩ hpW hp1 hstrict

theorem matched_square {p y : ℕ} (hp : p.Prime) (h : Sol a b c d N)
    (hpa : a ≤ p) (hpb : p ≤ b) (hp2 : b < 2 * p)
    (hy : y ∈ Finset.Icc c d) (hpy : p ∣ y)
    (huy : ∀ z ∈ Finset.Icc c d, p ∣ z → z = y) : p ^ 2 ∣ p + y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  have hux : ∀ x₁ ∈ Finset.Icc a b, ∀ x₂ ∈ Finset.Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ := by
    have hpx : ∀ x ∈ Finset.Icc a b, p ∣ x → x = p := by
      intro x hx hpx
      rw [Finset.mem_Icc] at hx
      obtain ⟨m, rfl⟩ := hpx
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hh | hh
        · rw [hh, mul_zero] at hx; omega
        · exact hh
      have hm2 : m < 2 := by
        have hlt : p * m < p * 2 := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hm : m = 1 := by omega
      rw [hm, Nat.mul_one]
    intro x₁ hx₁ x₂ hx₂ h1 h2
    rw [hpx x₁ hx₁ h1, hpx x₂ hx₂ h2]
  obtain ⟨x, hx, hpx, hsq⟩ :=
    Erdos288.NL5.matching ⟨ha, hab, hbc, hcd, hsum⟩ hp hy hpy huy hux
  rw [hux x hx p (Finset.mem_Icc.mpr ⟨hpa, hpb⟩) hpx (dvd_refl p)] at hsq
  exact hsq

theorem upper_multiple_ge_sq {p y : ℕ} (hp : p.Prime) (h : Sol a b c d N)
    (hpa : a ≤ p) (hpb : p ≤ b) (hp2 : b < 2 * p)
    (hy : y ∈ Finset.Icc c d) (hpy : p ∣ y)
    (huy : ∀ z ∈ Finset.Icc c d, p ∣ z → z = y) : p * (p - 1) ≤ y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := h
  have hsq : p ^ 2 ∣ p + y := matched_square hp ⟨ha, hab, hbc, hcd, hsum⟩ hpa hpb hp2 hy hpy huy
  obtain ⟨m, hm⟩ := hpy
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hh | hh
    · rw [hh, mul_zero] at hm
      rw [Finset.mem_Icc] at hy
      omega
    · exact hh
  have h' : p * p ∣ p * (m + 1) := by
    rw [pow_two] at hsq
    rw [hm] at hsq
    have heq : p * (m + 1) = p + p * m := by ring
    rwa [heq]
  have hpvd : p ∣ m + 1 :=
    (Nat.mul_dvd_mul_iff_left (by have := hp.two_le; omega)).mp h'
  obtain ⟨j, hj⟩ := hpvd
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with hh | hh
    · rw [hh, mul_zero] at hj; omega
    · exact hh
  have hmp1 : p ≤ m + 1 := by
    rw [hj]; exact Nat.le_mul_of_pos_right p hj1
  rw [hm]
  have : p - 1 ≤ m := by omega
  exact Nat.mul_le_mul_left p this

theorem band_prime_covered_by_two
    {p : ℕ} (hp : p.Prime) (h : Sol a b c d N) (hpa : a ≤ p) (hpb : p ≤ b) (hp2 : b < 2 * p)
    (r : ℕ) (hr : r ∈ Finset.Icc c d) (hpr : p ∣ r) :
    (∀ z ∈ Finset.Icc c d, p ∣ z → z = r) ∨ p ≤ d - c := by
  by_cases huniq : ∀ z ∈ Finset.Icc c d, p ∣ z → z = r
  · exact Or.inl huniq
  · right
    push Not at huniq
    obtain ⟨z, hz, hpz, hne⟩ := huniq
    rw [Finset.mem_Icc] at hr hz
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨hz1, hz2⟩ := hz
    rcases le_total r z with hle | hge
    · have hdvd : p ∣ z - r := Nat.dvd_sub hpz hpr
      have hzr : 0 < z - r := by omega
      have := Nat.le_of_dvd hzr hdvd
      omega
    · have hdvd : p ∣ r - z := Nat.dvd_sub hpr hpz
      have hzr : 0 < r - z := by omega
      have := Nat.le_of_dvd hzr hdvd
      omega



variable {a b c d N : ℕ}

/-- **Bertrand.**  If the lower block reaches down to `b/2` it contains a band prime. -/
theorem band_prime_exists {a b c d N : ℕ} (h : Sol a b c d N) (ha2 : a ≤ b / 2) (hb : 2 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ a ≤ p ∧ p ≤ b ∧ b < 2 * p := by
  obtain ⟨ha, _, _, _, _⟩ := h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 2) (by omega)
  have hb2 : b / 2 * 2 ≤ b := Nat.div_mul_le_self b 2
  refine ⟨p, hp, ?_, ?_, ?_⟩ <;> omega

namespace OMA.E288R3H2DR2

variable {a b c d N : ℕ}

/-- A separated two-block integral solution — verbatim from the master file. -/
private def Sol (a b c d N : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)

/-- **Nagura is enough for the residual case.**  (Pointwise-bound proof.) -/
theorem residual_from_nagura (h : Sol a b c d N) (hb30 : 30 ≤ b)
    (hlong : d - c < b - a) (ha2 : b / 2 < a)
    (hpf : ∀ p : ℕ, p.Prime → a ≤ p → p ≤ b → False)
    (hnag : ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x) : False := by
  obtain ⟨ha1, hab, hbc, hcd, hsum⟩ := h
  set x0 : ℕ := 5 * b / 6 with hx0
  -- Nagura at `x0`
  have hx25 : 25 ≤ x0 := by omega
  obtain ⟨q, hq, hxq, hq6⟩ := hnag x0 hx25
  -- `6 * x0 ≤ 5 * b` and `5 * b ≤ 6 * x0 + 5`
  have hA : 6 * x0 ≤ 5 * b := by
    have := Nat.div_mul_le_self (5 * b) 6
    rw [hx0]
    calc 6 * (5 * b / 6) = 5 * b / 6 * 6 := by ring
      _ ≤ 5 * b := this
  have hB : 5 * b ≤ 6 * x0 + 5 := by
    have h1 := Nat.div_add_mod (5 * b) 6
    have h2 := Nat.mod_lt (5 * b) (by norm_num : 0 < 6)
    rw [hx0]
    omega
  -- `q ≤ b`
  have hqb : q ≤ b := by
    have h5 : 5 * q ≤ 5 * b := le_trans hq6 hA
    omega
  -- `q ∉ [a,b]`, so `q < a` and `a ≥ x0 + 1`
  have hqa : q < a := by
    rcases Nat.lt_or_ge q a with hlt | hge
    · exact hlt
    · exact absurd (hpf q hq hge hqb) (by simp)
  -- `6m ≤ b + 5`
  have hm6 : 6 * (b - a + 1) ≤ b + 5 := by omega
  -- positivity
  have ha0 : (0 : ℚ) < a := by exact_mod_cast ha1
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  -- the two sum bounds
  have hLow : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      ≤ ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ := by
    have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ ≤ ((a : ℚ))⁻¹ := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hxa : (a : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx.1
      exact inv_anti₀ ha0 hxa
    calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
        ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ := Finset.sum_le_sum hterm
      _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ := by
          have hc : (Finset.Icc a b).card = b - a + 1 := by rw [Nat.card_Icc]; omega
          rw [hc]
  have hUp : (∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹)
      ≤ ((b - a : ℕ) : ℚ) * ((b : ℚ))⁻¹ := by
    have hterm : ∀ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹ ≤ ((b : ℚ))⁻¹ := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      have hzb : (b : ℚ) ≤ (z : ℚ) := by exact_mod_cast (by omega : b ≤ z)
      exact inv_anti₀ hb0 hzb
    calc (∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹)
        ≤ ∑ _z ∈ Finset.Icc c d, ((b : ℚ))⁻¹ := Finset.sum_le_sum hterm
      _ = ((Finset.Icc c d).card : ℚ) * ((b : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((d - c + 1 : ℕ) : ℚ) * ((b : ℚ))⁻¹ := by
          have hc : (Finset.Icc c d).card = d - c + 1 := by rw [Nat.card_Icc]; omega
          rw [hc]
      _ ≤ ((b - a : ℕ) : ℚ) * ((b : ℚ))⁻¹ := by
          have hdc : d - c + 1 ≤ b - a := by omega
          have hnn : (0 : ℚ) ≤ ((b : ℚ))⁻¹ := by positivity
          have : ((d - c + 1 : ℕ) : ℚ) ≤ ((b - a : ℕ) : ℚ) := by exact_mod_cast hdc
          exact mul_le_mul_of_nonneg_right this hnn
  -- the arithmetic core
  have harm : ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ + ((b - a : ℕ) : ℚ) * ((b : ℚ))⁻¹ < 1 := by
    have hm6q : (6 : ℚ) * ((b - a + 1 : ℕ) : ℚ) ≤ (b : ℚ) + 5 := by
      have h1 : ((6 * (b - a + 1) : ℕ) : ℚ) ≤ ((b + 5 : ℕ) : ℚ) := by exact_mod_cast hm6
      have h2 : ((6 * (b - a + 1) : ℕ) : ℚ) = 6 * ((b - a + 1 : ℕ) : ℚ) := by push_cast; ring
      have h3 : ((b + 5 : ℕ) : ℚ) = (b : ℚ) + 5 := by push_cast; ring
      linarith
    have ha2q : (b : ℚ) < 2 * (a : ℚ) := by
      have : b < 2 * a := by omega
      exact_mod_cast this
    have hM1 : (1 : ℚ) ≤ ((b - a + 1 : ℕ) : ℚ) := by
      have : 1 ≤ b - a + 1 := Nat.succ_le_succ (Nat.zero_le _)
      exact_mod_cast this
    have ha15 : (15 : ℚ) ≤ a := by
      have : 15 ≤ a := by omega
      exact_mod_cast this
    have hb30q : (30 : ℚ) ≤ b := by exact_mod_cast hb30
    have hba : ((b - a : ℕ) : ℚ) = (b : ℚ) - a := by
      exact Nat.cast_sub hab
    -- `(b+5)*b/6 + (b-a)*a < a*b`  ⟸  `b*b + 5*b < 6*a*a`
    have hstep : (b : ℚ) * b + 5 * b < 6 * a * a := by
      nlinarith [mul_lt_mul_of_pos_right ha2q ha0, mul_lt_mul_of_pos_left ha2q hb0,
        sq_nonneg ((b : ℚ) - 2 * a), ha15, ha2q]
    have hkey : ((b - a + 1 : ℕ) : ℚ) * b + ((b - a : ℕ) : ℚ) * a < a * b := by
      have hMq : ((b - a + 1 : ℕ) : ℚ) ≤ ((b : ℚ) + 5) / 6 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hMq (le_of_lt hb0), hba, hstep]
    -- divide both sides by `a*b > 0`
    have hpos : (0 : ℚ) < a * b := mul_pos ha0 hb0
    have hsuff : ((b - a + 1 : ℕ) : ℚ) / a + ((b - a : ℕ) : ℚ) / b
        = (((b - a + 1 : ℕ) : ℚ) * b + ((b - a : ℕ) : ℚ) * a) / (a * b) := by
      field_simp
    have htarget : ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ + ((b - a : ℕ) : ℚ) * ((b : ℚ))⁻¹
        = ((b - a + 1 : ℕ) : ℚ) / a + ((b - a : ℕ) : ℚ) / b := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [htarget, hsuff, div_lt_one hpos]
    exact hkey
  -- the right-hand side is `N ≥ 1`
  have hN1 : (1 : ℚ) ≤ ((N : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < ∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_pos (fun x hx => ?_) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
      have h1 : 1 ≤ x := le_trans ha1 (Finset.mem_Icc.mp hx).1
      have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast h1
      exact inv_pos.mpr this
    have hnn : (0 : ℚ) ≤ ∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹ :=
      Finset.sum_nonneg (fun z _ => by positivity)
    have : (0 : ℚ) < ((N : ℕ) : ℚ) := by linarith
    have hN0 : 0 < N := by exact_mod_cast this
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN0)
  -- contradiction
  have hlt : ((N : ℕ) : ℚ) < 1 := by
    have h2 := hsum
    linarith [hLow, hUp, harm]
  linarith


/-- **Inside the far cell `2*b < c` the lower block carries more than `3/4` of the harmonic mass,
hence `7*a ≤ 4*b + 3`.**  Nagura at `c` gives `5*d < 6*c` (`d_lt_six_fifths_c`), so the upper block
contributes at most `(d-c+1)/c ≤ 1/4`; as `N ≥ 1`, the lower block's sum exceeds `3/4`, and each of
its `b-a+1` terms is at most `1/a`.  This is the far-cell window `H(c,d) < 1/4 < H(a,b)` in kernel
form.  It does **not** imply `a ≤ b/2` (the bound is not tight; the true threshold is `a ≈ 0.47 b`
and `H(c,d) < 1/4 < H(a,b)` alone cannot give it). -/
theorem a_le_of_two_b_lt_c (h : Sol a b c d N) (hc2 : d - c + 1 < c) (hb50 : 50 ≤ b)
    (h2bc : 2 * b < c)
    (hnag : ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x) :
    7 * a ≤ 4 * b + 3 := by
  obtain ⟨ha1, hab, hbc, hcd, hsum⟩ := h
  have hc25 : 25 ≤ c := by omega
  have hc16 : 16 ≤ c := by omega
  have hd5 : 5 * d < 6 * c :=
    OMA.E288R3H2A.d_lt_six_fifths_c ⟨ha1, hab, hbc, hcd, hsum⟩ hc2 hc25 hnag
  have h4 : (d - c + 1) * 4 < c := by omega
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha1
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
  -- (1) the upper block contributes at most `1/4`
  have hUp : (∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹) < (1 : ℚ) / 4 := by
    have hterm : ∀ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹ ≤ ((c : ℚ))⁻¹ := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      have hcz : (c : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz.1
      exact inv_anti₀ hc0 hcz
    have hcard : (Finset.Icc c d).card = d - c + 1 := by rw [Nat.card_Icc]; omega
    have hstep : (∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹)
        ≤ ((d - c + 1 : ℕ) : ℚ) * ((c : ℚ))⁻¹ := by
      calc (∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹)
          ≤ ∑ _z ∈ Finset.Icc c d, ((c : ℚ))⁻¹ := Finset.sum_le_sum hterm
        _ = ((Finset.Icc c d).card : ℚ) * ((c : ℚ))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((d - c + 1 : ℕ) : ℚ) * ((c : ℚ))⁻¹ := by rw [hcard]
    have hquart : ((d - c + 1 : ℕ) : ℚ) * ((c : ℚ))⁻¹ < (1 : ℚ) / 4 := by
      have hc4 : ((d - c + 1 : ℕ) : ℚ) * 4 < (c : ℚ) := by exact_mod_cast h4
      have hle : ((d - c + 1 : ℕ) : ℚ) < (c : ℚ) / 4 := by linarith
      have hinv : (0 : ℚ) < ((c : ℚ))⁻¹ := by positivity
      have h1 : ((d - c + 1 : ℕ) : ℚ) * ((c : ℚ))⁻¹ < ((c : ℚ) / 4) * ((c : ℚ))⁻¹ :=
        mul_lt_mul_of_pos_right hle hinv
      have h2 : ((c : ℚ) / 4) * ((c : ℚ))⁻¹ = (1 : ℚ) / 4 := by
        have hne : (c : ℚ) ≠ 0 := ne_of_gt hc0
        field_simp
      linarith [h1, h2.le, h2.ge]
    exact lt_of_le_of_lt hstep hquart
  -- (2) `N ≥ 1`
  have hN1 : (1 : ℚ) ≤ ((N : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < ∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_pos (fun x hx => ?_) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
      have h1 : 1 ≤ x := le_trans ha1 (Finset.mem_Icc.mp hx).1
      have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast h1
      exact inv_pos.mpr this
    have hnn : (0 : ℚ) ≤ ∑ z ∈ Finset.Icc c d, ((z : ℕ) : ℚ)⁻¹ :=
      Finset.sum_nonneg (fun z _ => by positivity)
    have : (0 : ℚ) < ((N : ℕ) : ℚ) := by linarith
    have hN0 : 0 < N := by exact_mod_cast this
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN0)
  -- (3) the lower block's terms are each at most `1/a`
  have hLow : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      ≤ ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ := by
    have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ ≤ ((a : ℚ))⁻¹ := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hxa : (a : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx.1
      exact inv_anti₀ ha0 hxa
    have hcard : (Finset.Icc a b).card = b - a + 1 := by rw [Nat.card_Icc]; omega
    calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
        ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ := Finset.sum_le_sum hterm
      _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ := by rw [hcard]
  -- (4) `3/4 < (b-a+1)/a`
  have hS : (3 : ℚ) / 4 < ∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹ := by linarith
  have hlt : (3 : ℚ) / 4 < ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ := lt_of_lt_of_le hS hLow
  -- (5) clear denominators and finish in `ℕ`
  have hcross : (3 : ℚ) * (a : ℚ) < 4 * ((b - a + 1 : ℕ) : ℚ) := by
    have h4a : (0 : ℚ) < 4 * (a : ℚ) := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt h4a
    have e1 : (3 / 4 : ℚ) * (4 * (a : ℚ)) = 3 * (a : ℚ) := by ring
    have e2 : ((b - a + 1 : ℕ) : ℚ) * ((a : ℚ))⁻¹ * (4 * (a : ℚ))
        = 4 * ((b - a + 1 : ℕ) : ℚ) := by
      have hne : (a : ℚ) ≠ 0 := ne_of_gt ha0
      field_simp
    rw [e1, e2] at hmul
    exact hmul
  have hnat : 3 * a < 4 * (b - a + 1) := by
    have hq := hcross
    push_cast at hq
    exact_mod_cast hq
  omega

end OMA.E288R3H2DR2


variable {a b c d N : ℕ}

/-- **`a ≤ b` is forced** by the Nat-subtraction in the long-lower hypothesis. -/
theorem le_of_long_lower {a b c d : ℕ} (hcd : c < d) (hlong : d - c < b - a) : a ≤ b := by
  grind

/-- **`p·(p-1) ≤ d` with `p > b/2` contradicts the length bound `5d < 12b`** (for `b ≥ 50`). -/
private theorem prod_le_contra {p b d : ℕ} (hb50 : 50 ≤ b) (hp : b / 2 < p)
    (hle : p * (p - 1) ≤ d) (hd : 5 * d < 12 * b) : False := by
  have hk : 25 ≤ b / 2 := by omega
  have hb2 : b ≤ 2 * (b / 2) + 1 := by omega
  have hkp : b / 2 + 1 ≤ p := by omega
  have hprod : (b / 2 + 1) * (b / 2) ≤ p * (p - 1) := Nat.mul_le_mul hkp (by omega)
  have hexp : (b / 2 + 1) * (b / 2) = (b / 2) * (b / 2) + (b / 2) := by ring
  have hkk : 25 * (b / 2) ≤ (b / 2) * (b / 2) := Nat.mul_le_mul_right _ hk
  have h5 : 5 * ((b / 2 + 1) * (b / 2)) ≤ 5 * d := Nat.mul_le_mul_left 5 (le_trans hprod hle)
  omega

/-- **The reduction, v5: the target from TWO named hypotheses, `H2` narrowed to the regime
`2b < c`.**  `B = 50`.

`hnag` (Nagura, 6/5 form) is consumed in the two halves that `H2` leaves open: it gives
`5d < 6c` (hence `5d < 12b` when `c ≤ 2b`), which replaces the missing `d < 2b`, and it supplies
the high band prime at `3b/5`.  The band-prime mod-`p` kill is proved here, in the form that asks
only for `d < 4p`. -/
theorem erdos288_r3h2_of
    (hnag : ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x)
    (hbad : ∀ a b c d N : ℕ, OMA.E288R3H2A.Sol a b c d N → d - c + 1 < c → d - c < b - a →
      50 ≤ b → 2 * b < c → d < 2 * b) :
    ∃ B : ℕ, ∀ a b c d N : ℕ, 1 ≤ a → b < c → c < d → d - c < b - a → d - c + 1 < c →
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ) → b ≤ B := by
  refine ⟨50, ?_⟩
  intro a b c d N ha hbc hcd hlong hLc hsum
  by_contra hB
  push Not at hB
  have hb : 50 ≤ b := by omega
  have hab : a ≤ b := le_of_long_lower hcd hlong
  have hSol : Sol a b c d N := ⟨ha, hab, hbc, le_of_lt hcd, hsum⟩
  -- the length bound that replaces `d < 2b` in the regime `c ≤ 2b`
  have hd12 : 5 * d < 12 * b := by
    by_cases hc2b : 2 * b < c
    · have hd2b := hbad a b c d N hSol hLc hlong hb hc2b
      omega
    · push Not at hc2b
      exact OMA.E288R3H2A.d_lt_twelve_fifths_b hSol hLc (by omega) hc2b hnag
  by_cases ha2 : a ≤ b / 2
  · -- a band prime `p` with `d < 4p` cannot occur
    by_cases hc2b : 2 * b < c
    · obtain ⟨p, hp, hpa, hpb, hp2⟩ := band_prime_exists hSol ha2 (by omega)
      have hd4p : d < 4 * p := by
        have hd2b := hbad a b c d N hSol hLc hlong hb hc2b
        omega
      exact OMA.E288R3H2A.band_prime_contra (h := hSol) (hc2 := hLc) (hd4p := hd4p) (hp := hp)
        (hp7 := by omega) (hp11 := by omega) (hpa := hpa) (hpb := hpb) (hb2p := hp2)
        (hb8 := by omega)
        (hmatch := fun y hy hpy huniq => matched_square hp hSol hpa hpb hp2 hy hpy huniq)
    · -- complementary regime `c ≤ 2b`: take the band prime high, at `3b/5`
      push Not at hc2b
      obtain ⟨p, hp, hpx, hp5⟩ := hnag (3 * b / 5) (by omega)
      -- `3b + 1 ≤ 5p`, `p ≤ b`, `b < 2p` and `4p > 12b/5 > d`
      have h5p : 3 * b + 1 ≤ 5 * p := by
        have hx1 : 3 * b / 5 + 1 ≤ p := by omega
        have hmod : 3 * b ≤ 5 * (3 * b / 5) + 4 := by
          have h1 := Nat.div_add_mod (3 * b) 5
          have h2 : 3 * b % 5 < 5 := Nat.mod_lt _ (by norm_num)
          omega
        have h5x : 5 * (3 * b / 5 + 1) ≤ 5 * p := Nat.mul_le_mul_left 5 hx1
        omega
      have hq : 5 * (3 * b / 5) ≤ 3 * b := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self (3 * b) 5
      have hpb : p ≤ b := by omega
      have hpa : a ≤ p := by omega
      have hb2p : b < 2 * p := by omega
      have hd4p : d < 4 * p := by omega
      exact OMA.E288R3H2A.band_prime_contra (h := hSol) (hc2 := hLc) (hd4p := hd4p) (hp := hp)
        (hp7 := by omega) (hp11 := by omega) (hpa := hpa) (hpb := hpb) (hb2p := hb2p)
        (hb8 := by omega)
        (hmatch := fun y hy hpy huniq => matched_square hp hSol hpa hpb hb2p hy hpy huniq)
  · push Not at ha2
    refine OMA.E288R3H2DR2.residual_from_nagura hSol (by omega) hlong (by omega) ?_ hnag
    intro p hp hpa hpb
    -- the `p`-multiple of `[c,d]` is unique, so `matched_square` gives `p·(p-1) ≤ d`
    have hb2p : b < 2 * p := by omega
    obtain ⟨y, hy, hpy⟩ := OMA.E288R3H2A.exists_upper_multiple_of_band_prime hSol hp hpa hpb hb2p
    have hdcp : d - c < p := by omega
    have huniq : ∀ z ∈ Finset.Icc c d, p ∣ z → z = y := by
      intro z hz hpz
      by_contra hne
      have hgap := OMA.E288R3H2A.two_multiples_gap hp hy hz hpy hpz (Ne.symm hne)
      omega
    have hsq : p ^ 2 ∣ p + y := matched_square hp hSol hpa hpb hb2p hy hpy huniq
    exact prod_le_contra hb (by omega) (OMA.E288R3H2A.d_ge_of_sq_dvd hp hy hpy hsq) hd12

end OMA.E288R3H2D

namespace OMA.R_Erdos288_erdos_288_R3_H2_R4

/-- **`H1` — Nagura's theorem.**  For `x ≥ 25` there is a prime in `(x, 6x/5)`. -/
def H1 : Prop := ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x

/-- **`H2` — the bad cell, restricted to `2b < c`.**  In the long-lower regime above `b = 50`,
and only there, the upper end is below `2b`. -/
def H2 : Prop :=
  ∀ a b c d N : ℕ, OMA.E288R3H2A.Sol a b c d N → d - c + 1 < c → d - c < b - a → 50 ≤ b → 2 * b < c → d < 2 * b

/-- The target follows from `H1` and `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3.H2 := by
  intro h1 h2
  exact OMA.E288R3H2D.erdos288_r3h2_of h1 h2

end OMA.R_Erdos288_erdos_288_R3_H2_R4
