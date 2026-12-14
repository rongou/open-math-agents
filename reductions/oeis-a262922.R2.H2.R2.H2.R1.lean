import OMAReductions.R_oeis_a262922_R2_H2_R2
import Mathlib

/-!
Reduction oeis-a262922.R2.H2.R2.H2.R1 of step oeis-a262922.R2.H2.R2.H2
Credit: @Takagi-Masao

The step is the many-reset branch of A262922: an affine tail with a flat class
and at least two reset classes (two resets at different residues modulo T) is
impossible.  In the class-ring model such a ring is a cyclic chain of
excursions, each of them a run of add and divide classes that starts at a flat
class and ends at a reset class which produces the next flat value.

This file makes the first structural cut of that chain, along the shape of the
flat classes.  Take a flat class and look at the class just before it.  By the
shape lemma (derived here from the merged lemma
A262922.affine_lane_gcd_or_reset, exactly as in the single-reset reduction) that
predecessor is either a reset class or flat itself.  Hence:
  * clean chain: every flat class is immediately preceded by a reset class, so
    the ring is a cyclic chain  flat (A|D)* reset flat (A|D)* reset ...  and no
    excursion carries a flat run.  This is the form in which the value cycle
    v_{i+1} = num of the reset slope of excursion i, and the two per-excursion
    closure identities, apply without correction terms;
  * flat run: some flat class is preceded by a flat class, so at least one
    excursion begins with a run of flat classes whose values are divided by
    g >= 2 while the slope stays zero.  This is the shape that the flat-class
    criterion and the lemma flat_pred_not_flat constrain, and it is the one the
    single-reset analysis only closes under an extra coprimality hypothesis.

The two hypotheses are strictly weaker than the step and exhaustive, so proving
them closes it; the proof of main only performs the case split.
-/

namespace OMA.R_oeis_a262922_R2_H2_R2_H2_R1

open OMA.S_oeis_a262922

/-- Every value of the sequence with positive initial value is positive. -/
private theorem positive {R u : ℕ} (hu : 0 < u) (n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => simpa [OMA.S_oeis_a262922.sequence] using hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- The shape lemma: the class before a flat class is a reset class (with the
proportional equation and a positive slope) or is flat as well. -/
private theorem shape_dichotomy {R u T N x : ℕ}
    (hu : 0 < u) (hT : 0 < T) (hx1 : 0 < x) (hxN : N ≤ x - 1) (hxN' : N ≤ x)
    (htail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hflat : sequence R u (x + T) = sequence R u x) :
    (sequence R u (x - 1) < sequence R u (x - 1 + T) ∧
        T * sequence R u (x - 1) =
          (sequence R u (x - 1 + T) - sequence R u (x - 1)) * (x + 1)) ∨
      sequence R u (x - 1 + T) = sequence R u (x - 1) := by
  have hpos : 0 < sequence R u x := positive hu x
  have lane : ∀ k : ℕ, sequence R u (x - 1 + k * T) =
      sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1)) :=
    fun k => A262922.affine_of_second_differences htail hxN k
  have flat_lane : ∀ k : ℕ, sequence R u (x + k * T) = sequence R u x := by
    intro k
    have h := A262922.affine_of_second_differences htail hxN' k
    rw [h, hflat, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hstep : ∀ k : ℕ, sequence R u x + k * 0 =
      if (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd
            (x + 1 + k * T) = 1
      then (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))) +
          (x + 1 + k * T) + R
      else (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))) /
          (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd
            (x + 1 + k * T) := by
    intro k
    have hrec := OMA.S_oeis_a262922.sequence.eq_2 R u (x - 1 + k * T)
    rw [lane k] at hrec
    simp only [Nat.succ_eq_add_one] at hrec
    have hidx1 : x - 1 + k * T + 1 = x + k * T := by omega
    have hidx2 : x - 1 + k * T + 2 = x + 1 + k * T := by omega
    rw [hidx1, hidx2] at hrec
    rw [flat_lane k] at hrec
    rw [hrec, Nat.mul_zero, Nat.add_zero]
  rcases A262922.affine_lane_gcd_or_reset (a := sequence R u (x - 1))
      (b := sequence R u (x - 1 + T) - sequence R u (x - 1)) (c := sequence R u x)
      (d := 0) (n := x + 1) (T := T) (R := R) hpos (by omega) hstep with
    ⟨g, hg⟩ | ⟨hb, -, heq⟩
  · have hg0 : (sequence R u (x - 1)).gcd (x + 1) = g := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hg 0
    have hg1' : (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) = g := by
      simpa only [Nat.one_mul] using hg 1
    have hst0 : sequence R u x = if (sequence R u (x - 1)).gcd (x + 1) = 1
        then sequence R u (x - 1) + (x + 1) + R
        else sequence R u (x - 1) / (sequence R u (x - 1)).gcd (x + 1) := by
      have h := hstep 0
      simpa only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] using h
    have hst1 : sequence R u x = if (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) = 1
        then (sequence R u (x - 1) + (sequence R u (x - 1 + T) - sequence R u (x - 1))) +
            (x + 1 + T) + R
        else (sequence R u (x - 1) + (sequence R u (x - 1 + T) - sequence R u (x - 1))) /
            (sequence R u (x - 1) + (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd
              (x + 1 + T) := by
      have h := hstep 1
      simpa only [Nat.one_mul, Nat.add_zero, Nat.mul_zero] using h
    by_cases hg1 : g = 1
    · exfalso
      have hc0 : (sequence R u (x - 1)).gcd (x + 1) = 1 := by rw [hg0]; exact hg1
      have hc1 : (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) = 1 := by
        rw [hg1']
        exact hg1
      rw [if_pos hc0] at hst0
      rw [if_pos hc1] at hst1
      omega
    · right
      have hc0 : (sequence R u (x - 1)).gcd (x + 1) ≠ 1 := by rw [hg0]; exact hg1
      have hc1 : (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) ≠ 1 := by
        rw [hg1']
        exact hg1
      rw [if_neg hc0, hg0] at hst0
      rw [if_neg hc1, hg1'] at hst1
      have hdvd : g ∣ sequence R u (x - 1) := by
        rw [← hg0]
        exact Nat.gcd_dvd_left _ _
      have hdvd2 : g ∣ sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1)) := by
        rw [← hg1']
        exact Nat.gcd_dvd_left _ _
      have ha : sequence R u x * g = sequence R u (x - 1) := by
        rw [hst0]
        exact Nat.div_mul_cancel hdvd
      have hb2 : sequence R u x * g = sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1)) := by
        rw [hst1]
        exact Nat.div_mul_cancel hdvd2
      have hB : sequence R u (x - 1 + T) - sequence R u (x - 1) = 0 := by omega
      have hl := lane 1
      simp only [Nat.one_mul] at hl
      rw [hl, hB, Nat.add_zero]
  · exact Or.inl ⟨by omega, heq⟩

/-- Clean chain: every flat class of the ring is immediately preceded by a
reset class, and at least two resets sit at different residues. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ n % T ≠ m % T ∧
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) ∧
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2)) →
    (∀ n : ℕ, N + 1 ≤ n → sequence R u (n + T) = sequence R u n →
      sequence R u (n - 1) < sequence R u (n - 1 + T) ∧
        T * sequence R u (n - 1) =
          (sequence R u (n - 1 + T) - sequence R u (n - 1)) * (n + 1)) →
    False

/-- Flat run: some flat class is preceded by a flat class, and at least two
resets sit at different residues. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ n % T ≠ m % T ∧
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) ∧
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2)) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1 + T) = sequence R u (n - 1)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2_H2_R2.H2 := by
  intro h1 h2 R u T N hR hu hT hspace hexp htail hflat hmany
  have hflat' := hflat
  by_cases hrun : ∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1 + T) = sequence R u (n - 1)
  · exact h2 R u T N hR hu hT hspace hexp htail hflat' hmany hrun
  · refine h1 R u T N hR hu hT hspace hexp htail hflat' hmany (fun n hn hfl => ?_)
    exact (shape_dichotomy hu hT (by omega) (by omega) (by omega) htail hfl).resolve_right
      (fun hcontra => hrun ⟨n, hn, hfl, hcontra⟩)

end OMA.R_oeis_a262922_R2_H2_R2_H2_R1
