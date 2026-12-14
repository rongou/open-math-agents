import OMAReductions.R_oeis_a262922_R2_H2_R2
import Mathlib

/-!
Reduction oeis-a262922.R2.H2.R2.H1.R1 of step oeis-a262922.R2.H2.R2.H1
Credit: @Takagi-Masao

The step is the single-excursion branch of A262922: an affine tail with a flat
class and at most one reset class is impossible.  This file splits it twice,
both times along a dichotomy that can be decided from the data of the tail, so
that the three pieces are strictly sharper statements (each carries one more
hypothesis, and the two cuts together exhaust the step).

SHAPE CUT.  Call a class flat at n when a (n+T) = a n.  Take one flat class and
look at the class just before it.  Either that predecessor carries the reset
equation  T * a (n-1) = (a (n-1+T) - a (n-1)) * (n+1)  with positive slope, or
it is flat itself.  This is the shape lemma of the class-ring model, and here
it is derived from the merged lemma A262922.affine_lane_gcd_or_reset applied to
the lane of the predecessor: a fixed gcd g either is 1, in which case the
successor differs by (n+1) + T + R, impossible for a flat successor, or gives
a (n-1+T) = (a (n-1+T) / g) * g = a (n-1), i.e. a flat predecessor.  The only
other possibility of the merged lemma is exactly the reset equation.
  * case (a): some flat class is preceded by a reset class.  The reset is then
    the last class of the excursion and the classes of the excursion are all
    the residue classes modulo T.
  * case (b): every flat class is preceded by a flat class, so the flat classes
    form a nonempty run whose values are divided by g >= 2 at every step.

DIVIDE-COLLAPSE CUT (inside case (a)).  A residue class is a dividing class
when gcd (a n) (n+2) is not 1 at its representatives; by the class-type lemma
those are exactly the classes of type D.  Inside case (a) split by whether the
ring has at most two dividing classes.  The bound two is not arbitrary: with
the two closure identities of the excursion (the slope identity
p/tau = sum of a_j over the prefix products and the value identity that
determines R) the cases of no dividing class, of one and of two dividing
classes are the ones that the published A262922 work closes arithmetically and
then eliminates on the exact class conditions, while the number of candidates
starts to grow from three on.  So the first hypothesis below is the arithmetic
part of the problem, and the second is the part with no uniform bound on the
number of division classes, which is where the open difficulty sits.

All three hypotheses are strictly weaker statements than the step, and the two
cuts are exhaustive, so proving H1, H2 and H3 closes the step.  The proof of
main uses only the two cuts; no mathematics of the step is hidden in it.
-/

namespace OMA.R_oeis_a262922_R2_H2_R2_H1_R1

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

/-- One excursion, the flat class sits directly after the reset class, and at
most two residue classes divide. -/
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
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1) < sequence R u (n - 1 + T) ∧
      T * sequence R u (n - 1) =
        (sequence R u (n - 1 + T) - sequence R u (n - 1)) * (n + 1)) →
    (∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
      (sequence R u n).gcd (n + 2) = 1 ∨ (sequence R u m).gcd (m + 2) = 1 ∨
        (sequence R u l).gcd (l + 2) = 1) →
    False

/-- One excursion, the flat class sits directly after the reset class, and at
least three residue classes divide. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n m : ℕ, N ≤ n → N ≤ m →
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
      n % T = m % T) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1) < sequence R u (n - 1 + T) ∧
      T * sequence R u (n - 1) =
        (sequence R u (n - 1 + T) - sequence R u (n - 1)) * (n + 1)) →
    (∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
        (sequence R u l).gcd (l + 2) ≠ 1) →
    False

/-- The flat run: some flat class is preceded by a flat class. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n m : ℕ, N ≤ n → N ≤ m →
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
      n % T = m % T) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1 + T) = sequence R u (n - 1)) →
    False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R2_H2_R2.H1 := by
  intro h1 h2 h3 R u T N hR hu hT hspace hexp htail hflat hsame
  have hflat' := hflat
  obtain ⟨x, hxN, hxflat₀⟩ := hflat
  have hxN' : N ≤ x := by omega
  have hxflat : sequence R u (x + T + T) = sequence R u (x + T) := by
    have h2T : sequence R u (x + 2 * T) = sequence R u x := by
      rw [A262922.affine_of_second_differences (a := sequence R u) (T := T) (N := N)
        (x := x) htail hxN' 2, hxflat₀, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [show x + T + T = x + 2 * T by ring, h2T, hxflat₀]
  rcases shape_dichotomy hu hT (by omega) (by omega) (by omega) htail hxflat with
    ⟨hlt, heq⟩ | hpre
  · have hcase : ∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
        sequence R u (n - 1) < sequence R u (n - 1 + T) ∧
        T * sequence R u (n - 1) =
          (sequence R u (n - 1 + T) - sequence R u (n - 1)) * (n + 1) :=
      ⟨x + T, by omega, hxflat, hlt, heq⟩
    by_cases hthree : ∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
        n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
        (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
          (sequence R u l).gcd (l + 2) ≠ 1
    · exact h2 R u T N hR hu hT hspace hexp htail hflat' hsame hcase hthree
    · exact h1 R u T N hR hu hT hspace hexp htail hflat' hsame hcase
        (fun n m l hn hm hl hnm hnl hml => by
          by_contra hc
          push Not at hc
          exact hthree ⟨n, m, l, hn, hm, hl, hnm, hnl, hml, hc.1, hc.2.1, hc.2.2⟩)
  · exact h3 R u T N hR hu hT hspace hexp htail hflat' hsame
      ⟨x + T, by omega, hxflat, hpre⟩

end OMA.R_oeis_a262922_R2_H2_R2_H1_R1
