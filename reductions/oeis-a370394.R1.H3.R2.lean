import OMAReductions.R_oeis_a370394_R1
import Mathlib

/-!
For an even block entrance E, write E-1 = 3^a*u with u odd and not divisible by 3.
After a rising pairs and one division the next entrance has coordinate v = E'-1
satisfying 5^a*(E-1) = 3^a*(3*v+d), where d is 2 or 4. The rising-pair identity
also appears in the earlier A370394 itinerary work:
https://gist.github.com/lania980/a75fa25516a6db3a59d97880ea407fb7 .

The 666 initial values at most 36000 descend at iterate 35. Above that cutoff,
a putative non-descending orbit supplies the floor 108000. For a closed word,
telescoping at this floor traps its exponent sum per block strictly between
1142/531 and 157/73. These Farey neighbors force at least 604 blocks and an
exponent sum of at least 1299. The remaining finite-word question applies to
all high odd roots, including roots for which accessibility from the initial
progression has not been established. The other open case is escape to infinity.
-/

namespace TernaryWord

private def area (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => area a k + a k

theorem area_eq_sum (a : ℕ → ℕ) (m : ℕ) :
    area a m = ∑ i ∈ Finset.range m, a i := by
  induction m with
  | zero => simp [area]
  | succ m ih => rw [area, Finset.sum_range_succ, ih]

private def bias (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 5 ^ a k * bias a d k + 3 ^ (area a k + k + a k) * d k

theorem telescope (a d w : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i)) :
    5 ^ area a m * w 0 = 3 ^ (area a m + m) * w m + bias a d m := by
  induction m with
  | zero => simp [area, bias]
  | succ m ih =>
    have prefixEq := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have lastEq := step m (Nat.lt_succ_self m)
    have exponentEq : area a m + a m + (m + 1) = area a m + m + a m + 1 := by
      omega
    calc
      5 ^ area a (m + 1) * w 0 = 5 ^ a m * (5 ^ area a m * w 0) := by
        rw [area, pow_add]
        ac_rfl
      _ = 5 ^ a m * (3 ^ (area a m + m) * w m + bias a d m) := by rw [prefixEq]
      _ = 3 ^ (area a m + m) * (5 ^ a m * w m) + 5 ^ a m * bias a d m := by ring
      _ = 3 ^ (area a m + m) * (3 ^ a m * (3 * w (m + 1) + d m)) +
          5 ^ a m * bias a d m := by rw [lastEq]
      _ = 3 ^ (area a (m + 1) + (m + 1)) * w (m + 1) + bias a d (m + 1) := by
        simp only [area, bias, exponentEq, pow_add, pow_one]
        ring

theorem bias_eq_of_closes (a d w : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i))
    (closes : w m = w 0) :
    bias a d m = (5 ^ area a m - 3 ^ (area a m + m)) * w 0 := by
  have orbitEq := telescope a d w m step
  rw [closes] at orbitEq
  calc
    bias a d m = 5 ^ area a m * w 0 - 3 ^ (area a m + m) * w 0 := by omega
    _ = (5 ^ area a m - 3 ^ (area a m + m)) * w 0 := by rw [Nat.sub_mul]

theorem gap_pos_of_closes (a d w : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i))
    (closes : w m = w 0) (biasPositive : 0 < bias a d m) :
    0 < 5 ^ area a m - 3 ^ (area a m + m) := by
  have biasEq := bias_eq_of_closes a d w m step closes
  by_contra! nonPositive
  have gapZero : 5 ^ area a m - 3 ^ (area a m + m) = 0 := by omega
  simp [gapZero] at biasEq
  omega

theorem closes_of_bias_eq (a d w : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i))
    (powLe : 3 ^ (area a m + m) ≤ 5 ^ area a m)
    (biasEq : bias a d m = (5 ^ area a m - 3 ^ (area a m + m)) * w 0) :
    w m = w 0 := by
  have orbitEq := telescope a d w m step
  have scaledEq : 3 ^ (area a m + m) * w m = 3 ^ (area a m + m) * w 0 := by
    rw [biasEq, Nat.sub_mul] at orbitEq
    have scaledLe := Nat.mul_le_mul_right (w 0) powLe
    omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) scaledEq

theorem closes_iff_bias_eq (a d w : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i))
    (biasPositive : 0 < bias a d m) :
    w m = w 0 ↔ bias a d m = (5 ^ area a m - 3 ^ (area a m + m)) * w 0 := by
  constructor
  · exact bias_eq_of_closes a d w m step
  · intro biasEq
    have powLe : 3 ^ (area a m + m) ≤ 5 ^ area a m := by
      by_contra! powLt
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt powLt), zero_mul] at biasEq
      omega
    exact closes_of_bias_eq a d w m step powLe biasEq

end TernaryWord


namespace TernaryWord

theorem area_succ_shift (a : ℕ → ℕ) (m : ℕ) :
    area a (m + 1) = a 0 + area (fun i => a (i + 1)) m := by
  induction m with
  | zero => simp [area]
  | succ m ih =>
    change area a (m + 1) + a (m + 1) = a 0 + (area (fun i => a (i + 1)) m + a (m + 1))
    rw [ih]
    omega

theorem bias_succ_shift (a d : ℕ → ℕ) (m : ℕ) :
    bias a d (m + 1) = 5 ^ area (fun i => a (i + 1)) m * (3 ^ a 0 * d 0) +
      3 ^ (a 0 + 1) * bias (fun i => a (i + 1)) (fun i => d (i + 1)) m := by
  induction m with
  | zero => simp [bias, area]
  | succ m ih =>
    change 5 ^ a (m + 1) * bias a d (m + 1) +
        3 ^ (area a (m + 1) + (m + 1) + a (m + 1)) * d (m + 1) =
      5 ^ (area (fun i => a (i + 1)) m + a (m + 1)) * (3 ^ a 0 * d 0) +
        3 ^ (a 0 + 1) * (5 ^ a (m + 1) * bias (fun i => a (i + 1)) (fun i => d (i + 1)) m +
          3 ^ (area (fun i => a (i + 1)) m + m + a (m + 1)) * d (m + 1))
    have exponentEq : a 0 + area (fun i => a (i + 1)) m + (m + 1) + a (m + 1) =
        (a 0 + 1) + (area (fun i => a (i + 1)) m + m + a (m + 1)) := by omega
    rw [ih, area_succ_shift a m, exponentEq]
    simp only [pow_add, pow_one]
    ring

theorem first_step_of_word_eq (a d : ℕ → ℕ) (m z r : ℕ)
    (wordEq : 5 ^ area a (m + 1) * z =
      3 ^ (area a (m + 1) + (m + 1)) * r + bias a d (m + 1)) :
    ∃ y, 5 ^ a 0 * z = 3 ^ a 0 * (3 * y + d 0) ∧
      5 ^ area (fun i => a (i + 1)) m * y =
        3 ^ (area (fun i => a (i + 1)) m + m) * r +
          bias (fun i => a (i + 1)) (fun i => d (i + 1)) m := by
  let tailArea := area (fun i => a (i + 1)) m
  let p := 5 ^ tailArea
  let q := 3 ^ (a 0 + 1)
  let lhs := 5 ^ a 0 * z
  let digit := 3 ^ a 0 * d 0
  let tailRhs := 3 ^ (tailArea + m) * r + bias (fun i => a (i + 1)) (fun i => d (i + 1)) m
  have exponentEq : a 0 + tailArea + (m + 1) = (a 0 + 1) + (tailArea + m) := by omega
  have splitEq : p * lhs = q * tailRhs + p * digit := by
    rw [bias_succ_shift, area_succ_shift] at wordEq
    change 5 ^ (a 0 + tailArea) * z = 3 ^ (a 0 + tailArea + (m + 1)) * r +
      (p * digit + q * bias (fun i => a (i + 1)) (fun i => d (i + 1)) m) at wordEq
    rw [exponentEq, pow_add, pow_add] at wordEq
    calc
      p * lhs = (5 ^ a 0 * p) * z := by dsimp [lhs]; ring
      _ = q * (3 ^ (tailArea + m)) * r +
          (p * digit + q * bias (fun i => a (i + 1)) (fun i => d (i + 1)) m) := wordEq
      _ = q * tailRhs + p * digit := by dsimp [tailRhs]; ring
  have productEq : p * (lhs - digit) = q * tailRhs := by
    rw [Nat.mul_sub]
    omega
  have coprime : q.Coprime p := (by decide : Nat.Coprime 3 5).pow (a 0 + 1) tailArea
  have divides : q ∣ lhs - digit :=
    coprime.dvd_of_dvd_mul_left (productEq ▸ Nat.dvd_mul_right q tailRhs)
  obtain ⟨y, quotientEq⟩ := divides
  have digitLe : digit ≤ lhs := by
    apply Nat.le_of_mul_le_mul_left (c := p) _ (by dsimp [p]; positivity)
    omega
  have headEq : lhs = q * y + digit := by omega
  have tailEq : q * (p * y) = q * tailRhs := by
    calc
      q * (p * y) = p * (q * y) := by ring
      _ = p * (lhs - digit) := by rw [quotientEq]
      _ = q * tailRhs := productEq
  refine ⟨y, ?_, Nat.eq_of_mul_eq_mul_left (by dsimp [q]; positivity) tailEq⟩
  calc
    5 ^ a 0 * z = q * y + digit := headEq
    _ = 3 ^ a 0 * (3 * y + d 0) := by simp only [q, digit, pow_succ]; ring

theorem realize (a d : ℕ → ℕ) (m z r : ℕ)
    (wordEq : 5 ^ area a m * z = 3 ^ (area a m + m) * r + bias a d m) :
    ∃ w : ℕ → ℕ, w 0 = z ∧ w m = r ∧
      ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i) := by
  induction m generalizing a d z r with
  | zero =>
    simp [area, bias] at wordEq
    exact ⟨fun _ => z, rfl, wordEq, by simp⟩
  | succ m ih =>
    obtain ⟨y, headEq, tailEq⟩ := first_step_of_word_eq a d m z r wordEq
    obtain ⟨w, startEq, endEq, step⟩ :=
      ih (fun i => a (i + 1)) (fun i => d (i + 1)) y r tailEq
    let orbit : ℕ → ℕ
      | 0 => z
      | k + 1 => w k
    refine ⟨orbit, rfl, endEq, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [orbit, startEq] using headEq
    | succ i => exact step i (Nat.lt_of_succ_lt_succ hi)

theorem realize_cycle (a d : ℕ → ℕ) (m z : ℕ)
    (powLe : 3 ^ (area a m + m) ≤ 5 ^ area a m)
    (biasEq : bias a d m = (5 ^ area a m - 3 ^ (area a m + m)) * z) :
    ∃ w : ℕ → ℕ, w 0 = z ∧ w m = z ∧
      ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i) := by
  apply realize
  rw [biasEq, Nat.sub_mul]
  have scaledLe := Nat.mul_le_mul_right z powLe
  omega

theorem step_divisibility (a d z y : ℕ)
    (step : 5 ^ a * z = 3 ^ a * (3 * y + d)) :
    3 ^ a ∣ z ∧ 5 ^ a * (z / 3 ^ a) = 3 * y + d := by
  have coprime : (3 ^ a).Coprime (5 ^ a) := (by decide : Nat.Coprime 3 5).pow a a
  have divides : 3 ^ a ∣ z := coprime.dvd_of_dvd_mul_left (step ▸ Nat.dvd_mul_right _ _)
  refine ⟨divides, Nat.eq_of_mul_eq_mul_left (n := 3 ^ a) (by positivity) ?_⟩
  calc
    3 ^ a * (5 ^ a * (z / 3 ^ a)) = 5 ^ a * ((z / 3 ^ a) * 3 ^ a) := by ring
    _ = 5 ^ a * z := by rw [Nat.div_mul_cancel divides]
    _ = 3 ^ a * (3 * y + d) := step

theorem step_mod_three (a d z y : ℕ)
    (step : 5 ^ a * z = 3 ^ a * (3 * y + d)) :
    3 ^ a ∣ z ∧ 5 ^ a * (z / 3 ^ a) ≡ d [MOD 3] := by
  obtain ⟨divides, quotientEq⟩ := step_divisibility a d z y step
  refine ⟨divides, ?_⟩
  unfold Nat.ModEq
  rw [quotientEq]
  omega

theorem step_mod_two (a d z y : ℕ) (digitEven : d % 2 = 0)
    (step : 5 ^ a * z = 3 ^ a * (3 * y + d)) : z % 2 = y % 2 := by
  have fivePow : 5 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have threePow : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have parityEq := congrArg (fun n : ℕ => n % 2) step
  change (5 ^ a * z) % 2 = (3 ^ a * (3 * y + d)) % 2 at parityEq
  rw [Nat.mul_mod (5 ^ a), Nat.mul_mod (3 ^ a)] at parityEq
  simp only [fivePow, threePow, one_mul, Nat.mod_mod] at parityEq
  omega

theorem realize_positive_odd_cycle (a d : ℕ → ℕ) (m z : ℕ)
    (zOdd : z % 2 = 1) (digits : ∀ i < m, d i = 2 ∨ d i = 4)
    (powLe : 3 ^ (area a m + m) ≤ 5 ^ area a m)
    (biasEq : bias a d m = (5 ^ area a m - 3 ^ (area a m + m)) * z) :
    ∃ w : ℕ → ℕ, w 0 = z ∧ w m = z ∧
      (∀ i ≤ m, 0 < w i ∧ w i % 2 = 1) ∧
      ∀ i < m, 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i) := by
  obtain ⟨w, startEq, endEq, step⟩ := realize_cycle a d m z powLe biasEq
  refine ⟨w, startEq, endEq, ?_, step⟩
  have allOdd : ∀ i ≤ m, w i % 2 = 1 := by
    intro i hi
    induction i with
    | zero => simpa [startEq] using zOdd
    | succ i ih =>
      have before : i < m := Nat.lt_of_succ_le hi
      have digitEven : d i % 2 = 0 := by rcases digits i before with h | h <;> simp [h]
      rw [← step_mod_two (a i) (d i) (w i) (w (i + 1)) digitEven (step i before)]
      exact ih (Nat.le_of_lt before)
  intro i hi
  exact ⟨by have := allOdd i hi; omega, allOdd i hi⟩

end TernaryWord

namespace OMA.R_oeis_a370394_R1_H3_R2
open OMA.S_oeis_a370394 TernaryWord

/-- Any failure produces a large odd orbit, with one exact affine identity per block. -/
def H1 : Prop := ∀ n : ℕ, n % 54 = 45 → (∀ t, n ≤ f^[t] n) →
  36000 < n ∧ ∃ w a d : ℕ → ℕ, w 0 = 5*n ∧
    (∀ i, Odd (w i) ∧ 3*n ≤ w i) ∧
    (∀ i, (d i = 2 ∨ d i = 4) ∧ 5^(a i)*w i = 3^(a i)*(3*w (i+1)+d i))

/-- A return above the floor yields a long word and an explicit integral root. -/
def H2 : Prop := ∀ w a d : ℕ → ℕ, (∀ i, 108000 ≤ w i) →
  (∀ i, (d i = 2 ∨ d i = 4) ∧ 5^(a i)*w i = 3^(a i)*(3*w (i+1)+d i)) →
  ∀ m : ℕ, 0 < m → w m = w 0 →
    604 ≤ m ∧ 1299 ≤ area a m ∧ bias a d m = (5^(area a m)-3^(area a m+m))*w 0

/-- Exclude an integral cycle root for the remaining lengths and exponent sums. -/
def H3 : Prop := ∀ (m : ℕ) (a d : ℕ → ℕ) (z : ℕ),
  604 ≤ m → 1299 ≤ area a m → (∀ i < m, d i = 2 ∨ d i = 4) →
  Odd z → 108000 ≤ z → bias a d m ≠ (5^(area a m)-3^(area a m+m))*z

/-- A large orbit starting in this class cannot stay above the floor and escape to infinity. -/
def H4 : Prop := ∀ (n : ℕ) (w a d : ℕ → ℕ), n % 54 = 45 → 36000 < n →
  w 0 = 5*n → (∀ i, Odd (w i) ∧ 3*n ≤ w i) →
  (∀ i, (d i = 2 ∨ d i = 4) ∧ 5^(a i)*w i = 3^(a i)*(3*w (i+1)+d i)) →
  ¬ Filter.Tendsto w Filter.atTop Filter.atTop

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a370394_R1.H3 := by
  intro compress certify noRoot noEscape n hn
  by_contra! noDrop
  obtain ⟨large,w,a,d,start,states,step⟩ := compress n hn noDrop
  apply noEscape n w a d hn large start states step
  apply Function.Injective.nat_tendsto_atTop
  have different (s t : ℕ) (hst : s<t) : w s ≠ w t := by
    intro eq
    let m := t-s
    have hm : 0 < m := by dsimp [m]; omega
    have ht : s+m=t := by dsimp [m]; omega
    have floor (i : ℕ) : 108000 ≤ w (s+i) := by have := (states (s+i)).2; omega
    have shifted (i : ℕ) := step (s+i)
    obtain ⟨len,mass,root⟩ := certify (fun i => w (s+i)) (fun i => a (s+i))
      (fun i => d (s+i)) floor shifted m hm (by simpa only [ht,Nat.add_zero] using eq.symm)
    exact noRoot m _ _ (w s) len mass (fun i _ => (shifted i).1) (states s).1
      (by have := (states s).2; omega) (by simpa using root)
  intro s t eq
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (different _ _ h eq)
  · exact h
  · exact False.elim (different _ _ h eq.symm)

end OMA.R_oeis_a370394_R1_H3_R2

namespace OMA.R_oeis_a370394_R1_H3_R2
open TernaryWord

/-- A numerical counterexample to H3 reconstructs the entire closed path over the naturals. -/
theorem path_of_root (bad : ¬ H3) :
    ∃ (m z : ℕ) (w a d : ℕ → ℕ), 604 ≤ m ∧ 1299 ≤ ∑ i ∈ Finset.range m, a i ∧
      Odd z ∧ 108000 ≤ z ∧ w 0 = z ∧ w m = z ∧
      ∀ i < m, (d i = 2 ∨ d i = 4) ∧ 5^(a i)*w i = 3^(a i)*(3*w (i+1)+d i) := by
  classical
  unfold H3 at bad
  push_neg at bad
  obtain ⟨m,a,d,z,hm,ha,hd,hz,hfloor,eq⟩ := bad
  have pos : 0 < bias a d m := by
    cases m with
    | zero => omega
    | succ j =>
      have hdj : 0 < d j := by have := hd j (Nat.lt_succ_self j); omega
      change 0 < 5^(a j)*bias a d j + 3^(area a j+j+a j)*d j
      positivity
  have hs : 3^(area a m+m) ≤ 5^(area a m) := by
    by_contra! lt
    rw [Nat.sub_eq_zero_of_le lt.le,zero_mul] at eq
    omega
  obtain ⟨w,first,last,step⟩ := realize_cycle a d m z hs eq
  refine ⟨m,z,w,a,d,hm,?_,hz,hfloor,first,last,fun i hi => ⟨hd i hi,step i hi⟩⟩
  simpa only [area_eq_sum] using ha

end OMA.R_oeis_a370394_R1_H3_R2

