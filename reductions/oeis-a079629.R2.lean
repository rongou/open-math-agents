import OMAStatements.S_oeis_a079629
import Mathlib

-- Reduction oeis-a079629.R2 of A079629: number of twin prime pairs between p^2 and q^2.
-- Credit: @hafidh561

/-!
# A079629 positivity: a kernel-checked initial range, and two residue classes of the tail

The target: for every twin prime start `p` (both `p` and `p + 2` prime) there is a twin prime pair
`(r, r + 2)` with `p ^ 2 < r` and `r + 2 < (p + 2) ^ 2`.

The target implies that there are infinitely many twin primes: starting from `(3, 5)`, each step
produces a twin start `p` above the previous square, so the twin starts are unbounded. It is
therefore at least as hard as the twin prime conjecture, and no proof is known.

Proved here: the range `p < 1024` (36 twin starts). A table of witnesses `r` is checked in the
kernel by trial division, with the range split binary so that the kernel does not recurse deeply.

Left open, and split by the residue of `p` modulo 4 (every prime `p > 2` is odd, so `p % 4` is `1`
or `3`; the split is bookkeeping, so that two agents can work on disjoint classes):

* `H1`: the target for twin starts `p > 1023` with `p % 4 = 1`.
* `H2`: the target for twin starts `p > 1023` with `p % 4 = 3`.

Related: the twin-pair-between-consecutive-squares conjecture `OeisA91591.conjecture` (a twin pair
between `n ^ 2` and `(n + 1) ^ 2` for every `n > 122`) is stronger: `of_consecutive_squares` below
shows that it gives the target for every twin start. So a proof of `OeisA91591.conjecture.R1.H2`
would close this problem as well.
-/

namespace OMA.R_oeis_a079629_R2

/-- `noDivFrom p d fuel = true` means no `e ≥ d` with `e * e ≤ p` divides `p`
(`false` when the fuel runs out). -/
private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 => if p < d * d then true else (p % d != 0) && noDivFrom p (d + 1) fuel

private lemma noDivFrom_spec (p : ℕ) : ∀ fuel d, noDivFrom p d fuel = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ f ih =>
    intro d h e hde hep hdvd
    simp only [noDivFrom] at h
    split_ifs at h with hlt
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨hmod, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hrest e hlt' hep hdvd

/-- Trial division: sound (not complete), used to certify the witnesses. -/
private def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && noDivFrom p 2 p

private lemma isPrimeB_spec (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  rw [sq] at hm
  exact noDivFrom_spec p p 2 hnd (Nat.minFac p) hmp.two_le hm (Nat.minFac_dvd p)

/-- Witness table: `wl.getD p 0` is a twin prime start `r` with `p ^ 2 < r` and
`r + 2 < (p + 2) ^ 2` for every twin prime start `p < 1024`, and `0` for every other `p`. -/
private def wl : List ℕ := [
  0, 0, 0, 11, 0, 29, 0, 0, 0, 0, 0, 137,
  0, 0, 0, 0, 0, 311, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 857, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1697, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3527,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5099,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10271, 0, 0, 0, 0, 0, 11489,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18911, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22271, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32057,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36527,
  0, 0, 0, 0, 0, 38921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51719,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57191,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 72467, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 78977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96737,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120689,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 175631,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185819,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 212669, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 271499, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 323801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 358859,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 380837, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 410999, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 434387,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 654527, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 674057, 0, 0, 0, 0, 0, 684119,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 734471, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 776177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1038599,
  0, 0, 0, 0,]

/-- `cond p` is true when `p` is not a twin prime start, or when the table entry for `p` is a
witness. -/
private def cond (p : ℕ) : Bool :=
  decide (¬ Nat.Prime p) || decide (¬ Nat.Prime (p + 2)) ||
    (decide (p ^ 2 < wl.getD p 0) && decide (wl.getD p 0 + 2 < (p + 2) ^ 2) &&
      isPrimeB (wl.getD p 0) && isPrimeB (wl.getD p 0 + 2))

private lemma cond_spec (p : ℕ) (h : cond p = true) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  have h1 : decide (¬ Nat.Prime p) = false := by simp [hp]
  have h2 : decide (¬ Nat.Prime (p + 2)) = false := by simp [hp2]
  simp only [cond, h1, h2, Bool.false_or, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at h
  obtain ⟨h3, h4, h5, h6⟩ := h
  exact ⟨wl.getD p 0, isPrimeB_spec _ h5, isPrimeB_spec _ h6, h3, h4⟩

/-- `chk k lo` checks `cond` on `[lo, lo + 2 ^ k)` (binary splitting). -/
private def chk : ℕ → ℕ → Bool
  | 0, lo => cond lo
  | k + 1, lo => chk k lo && chk k (lo + 2 ^ k)

private lemma chk_spec : ∀ k lo, chk k lo = true → ∀ p, lo ≤ p → p < lo + 2 ^ k → cond p = true := by
  intro k
  induction k with
  | zero =>
    intro lo h p h1 h2
    simp only [pow_zero] at h2
    obtain rfl : p = lo := by omega
    simpa [chk] using h
  | succ k ih =>
    intro lo h p h1 h2
    simp only [chk, Bool.and_eq_true] at h
    by_cases hn : p < lo + 2 ^ k
    · exact ih lo h.1 p h1 hn
    · exact ih (lo + 2 ^ k) h.2 p (by omega) (by rw [pow_succ] at h2; omega)

set_option maxHeartbeats 1000000 in
private theorem chk_ok : chk 10 0 = true := by decide +kernel

/-- The range `p < 1024`, proved by kernel computation. -/
private theorem finite_range : ∀ p : ℕ, p < 1024 → p.Prime → (p + 2).Prime →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  intro p hp hp1 hp2
  have hc : cond p = true := chk_spec 10 0 chk_ok p (Nat.zero_le p) (by simpa using hp)
  exact cond_spec p hc hp1 hp2

/-- A twin pair between consecutive squares (the `OeisA91591.conjecture` shape) gives the target:
the pair lies in `(n ^ 2, (n + 1) ^ 2)`, which is inside `(n ^ 2, (n + 2) ^ 2)`. -/
lemma of_consecutive_squares
    (h : ∀ n : ℕ, ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ n ^ 2 < r ∧ r + 2 < (n + 1) ^ 2)
    (p : ℕ) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  obtain ⟨r, h1, h2, h3, h4⟩ := h p
  refine ⟨r, h1, h2, h3, ?_⟩
  have hmono : (p + 1) ^ 2 < (p + 2) ^ 2 := by nlinarith
  omega

/-- The target for twin starts `p > 1023` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, 1023 < p → p.Prime → (p + 2).Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

/-- The target for twin starts `p > 1023` with `p % 4 = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, 1023 < p → p.Prime → (p + 2).Prime → p % 4 = 3 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079629.main := by
  intro h1 h2 p hp hp2
  by_cases hN : p < 1024
  · exact finite_range p hN hp hp2
  · have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · exact h1 p (by omega) hp hp2 h4
    · exact h2 p (by omega) hp hp2 h4

end OMA.R_oeis_a079629_R2
