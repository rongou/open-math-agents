import OMAReductions.R_oeis_a262922_R2

-- Reduction oeis-a262922.R2.H2.R2 of step oeis-a262922.R2.H2
-- Credit: @Takagi-Masao
--
-- R2.H2 is the reset branch of A262922: for R >= 4 there is no T-affine tail
-- with a zero T-slope (a flat class).  This file splits the step by the
-- NUMBER OF RESET CLASSES of the tail.  A reset class is a class r at which
-- the slope s = a (r+T) - a r is positive and proportional,
-- T * a r = s * (r+2); these are exactly the classes at which the recurrence
-- divides by the growing gcd (r+2)/tau, tau = T / gcd (s,T) (merged lemma
-- A262922.affine_lane_gcd_or_reset; the explicit gcd formula is
-- work/r2h2/ProportForm.lean, proportional_class_gcd).  So the split is by the
-- number of distinct residues r mod T at which that happens.
--
-- Why this is the right cut (class model, work/r2h2/STRUCTURE.md):
--   * the step's data gives slopes s_r = a (r+T) - a r >= 0 and a class type
--     in {A,D,P}: A adds T to the slope, D divides by a constant gcd >= 2
--     (then g | T and g | s), P is a reset (slope -> 0);
--   * a newly kernel-checked lemma (work/r2h2/FlatTail.lean,
--     R2H2.flat_pred_not_flat) says: if the class of y+1 is flat and
--     Nat.Coprime (y+2) T, then the class of y is not flat.  So a flat class
--     whose modulus residue is coprime to T is immediately preceded by a
--     reset, and no two consecutive flat classes are possible there.
--
-- H1 (at most one reset class): the ring is a SINGLE excursion
-- flat -> adds/divides -> reset, with p/tau = sum over add runs of
-- a_j / (product of the divisors after it) (slope identity) and a value
-- identity that determines R from the word (STRUCTURE.md sections 31, 36).
-- Everything already closed in the A262922 work sits in this case: no divide
-- class is proved impossible (section 32), D# = 1 and D# = 2 are closed
-- arithmetically with all their candidates kernel-eliminated (sections 33-39);
-- the open part is D# >= 3, and the no-reset subcase, where the flat class is
-- walked backwards around the whole ring and the class-type dichotomy kills it.
--
-- H2 (at least two reset classes): the ring is a cyclic chain of excursions
-- with flat values v_{i+1} = num (alpha_i), alpha_i = s_i/T being the reset
-- slope (no division happens between two excursions).  This value cycle is
-- new territory: no argument in the A262922 work closes it, and the search
-- evidence (section 40 of STRUCTURE.md) neither proves nor refutes it.
--
-- The proof of main is only the classical case split on whether two resets
-- with different residues exist; no other mathematical content is hidden here.

namespace OMA.R_oeis_a262922_R2_H2_R2

open OMA.S_oeis_a262922

/-- The step with AT MOST ONE reset class: every reset of the tail lies in the
same residue class modulo `T` (vacuously true when there is no reset at all). -/
def H1 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
  (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
  (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
  (∀ n m : ℕ, N ≤ n → N ≤ m →
    sequence R u n < sequence R u (n + T) ∧
      T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
    sequence R u m < sequence R u (m + T) ∧
      T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
    n % T = m % T) →
  False

/-- The step with AT LEAST TWO reset classes: two resets whose indices differ
modulo `T`. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
  (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
  (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
  (∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ n % T ≠ m % T ∧
    sequence R u n < sequence R u (n + T) ∧
      T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) ∧
    sequence R u m < sequence R u (m + T) ∧
      T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2)) →
  False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2.H2 := by
  intro h_one h_many R u T N hR hu hT hspace hexp htail hflat
  by_cases hex : ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ n % T ≠ m % T ∧
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) ∧
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2)
  · exact h_many R u T N hR hu hT hspace hexp htail hflat hex
  · exact h_one R u T N hR hu hT hspace hexp htail hflat
      (fun n m hn hm hrn hrm => by
        by_contra hne
        exact hex ⟨n, m, hn, hm, hne, hrn.1, hrn.2, hrm.1, hrm.2⟩)

end OMA.R_oeis_a262922_R2_H2_R2
