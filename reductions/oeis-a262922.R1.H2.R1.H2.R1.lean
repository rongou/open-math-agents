import OMAReductions.R_oeis_a262922_R1_H2_R1

-- Credit: @Takagi-Masao
-- Reduction `oeis-a262922.R1.H2.R1.H2.R1`: narrows the last leaf of the R1 route.
--
-- Two inputs come from PR #280392's proof of `oeis-a262922.R1.H2.R1.H1`:
--  * a reset at `x` is again a reset at `x + T` (periodicity + the affine increment), so
--    "at most one reset in `N`" is contradictory and the single-excursion-per-period case
--    has to be isolated by residue class, not by counting resets;
--  * in an affine tail with a zero slope and `R >= 4` the period has two distinct prime
--    divisors (`mixed_period_two_primes`, reproved below).


-- Credit: @Takagi-Masao

/-!
The uniqueness premise of H1 compares natural indices. The short proof at the
end uses a shift by T, which preserves a reset and its residue class.

For the question of a single reset *class*, the same shift gives no
contradiction. We prove a separate restriction that also applies in that
case. In any affine tail with a zero slope and R ≥ 4, at least two distinct
primes divide the period. This uses only the first two steps starting from
a constant lane of minimum value.
-/

namespace A262922.MixedR

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

/-- On a lane with nonzero determinant, all prime factors of the determinant
divide T. Otherwise the two progressions vanish simultaneously modulo such
a prime at some translate, but the fixed gcd divides T. -/
theorem prime_support
    (hu : 0 < u) (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (x : ℕ) {D : ℕ} (hD : 0 < D)
    (he : T * sequence R u (N+x) = (d x).val * (N+x+2) + D) :
    ∀ p : ℕ, p.Prime → p ∣ D → p ∣ T := by
  intro p hp hpD
  by_contra hpt
  rcases lane_trichotomy hper haff hu x with ⟨g, hg⟩ | ⟨_, _, hr⟩
  · let A := sequence R u (N+x)
    let B := (d x).val
    let M := N+x+2
    have hgcd (k : ℕ) : (A + k*B).gcd (M + k*T) = g := by
      dsimp [A, B, M]
      rw [← affine hper haff x k, Nat.add_right_comm (N+x) 2 (k*T)]
      exact hg k
    have hdet : (p : ℤ) ∣ (B : ℤ) * M - (T : ℤ) * A := by
      have h : (T : ℤ) * A = (B : ℤ) * M + (D : ℤ) := by exact_mod_cast he
      have hd : (p : ℤ) ∣ (D : ℤ) := by exact_mod_cast hpD
      rw [h, show (B : ℤ) * M - ((B : ℤ) * M + D) = -(D : ℤ) by ring]
      exact hd.neg_right
    obtain ⟨k, hm, ha⟩ := exists_common_zero_of_prime_dvd
      (A := M) (B := T) (M := A) (T := B) (d := 1) hp
      (by simpa only [Nat.div_one] using hpt) (by simpa only [Nat.div_one] using hdet)
    simp only [Nat.div_one] at hm ha
    have hpg := Nat.dvd_gcd ha hm
    rw [hgcd, fixed_divisor_eq hgcd] at hpg
    exact hpt (hpg.trans dvd_of_fixed.2.2.2)
  · omega

/-- In an interval [a, 2a) with a positive, two different integers cannot both
have all their prime factors in a single prime power. -/
theorem close_pair {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < 2*a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ∨ p ∣ b → p ∣ T) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ T ∧ q ∣ T ∧ p ≠ q := by
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hpt := h p hp (Or.inr hpb)
  by_contra hno
  have huniq (q : ℕ) (hq : q.Prime) (hqt : q ∣ T) : q = p := by
    by_contra hne
    exact hno ⟨q, p, hq, hp, hqt, hpt, hne⟩
  have pure (n : ℕ) (hn : 0 < n) (he : n = a ∨ n = b) : ∃ i : ℕ, n = p ^ i := by
    obtain ⟨i, c, hc, hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    refine ⟨i, ?_⟩
    have hc1 : c = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hne
      have hqn : q ∣ n := hi.symm ▸ dvd_mul_of_dvd_right hqc (p ^ i)
      have hqp : q = p := huniq q hq (h q hq (by
        rcases he with rfl | rfl
        · exact Or.inl hqn
        · exact Or.inr hqn))
      exact hc (hqp ▸ hqc)
    simpa only [hc1, mul_one] using hi
  obtain ⟨i, hi⟩ := pure a ha (Or.inl rfl)
  obtain ⟨j, hj⟩ := pure b (ha.trans hab) (Or.inr rfl)
  have hij : i < j := by
    by_contra! hji
    have hd : b ∣ a := by rw [hi, hj]; exact pow_dvd_pow p hji
    exact (Nat.not_le_of_lt hab) (Nat.le_of_dvd ha hd)
  have hd : p^(i+1) ∣ b := by rw [hj]; exact pow_dvd_pow p hij
  have hle := Nat.le_of_dvd (ha.trans hab) hd
  rw [pow_succ, ← hi] at hle
  nlinarith [hp.two_le]

/-- Among lanes with zero slope, take one with least value. Division would
give a smaller value on another lane of zero slope. -/
theorem flat_add (hu : 0 < u) (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hflat : ∃ x, (d x).val = 0) :
    ∃ x, (d x).val = 0 ∧ ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1 := by
  classical
  have hex : ∃ a, ∃ x, (d x).val = 0 ∧ sequence R u (N+x) = a := by
    obtain ⟨x, hx⟩ := hflat
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hex
  refine ⟨x, hx, ?_⟩
  rcases lane_trichotomy hper haff hu x with ⟨g, hg⟩ | ⟨hpos, _⟩
  · by_cases hg1 : g = 1
    · exact fun k => (hg k).trans hg1
    have hgpos : 0 < g := (hg 0) ▸ Nat.gcd_pos_of_pos_right _ (by omega)
    have hg2 : 2 ≤ g := by omega
    have hz := lane_div_zero hper haff hg2 hg hx
    have hmin : Nat.find hex ≤ sequence R u (N+x+1) :=
      Nat.find_min' hex ⟨x+1, hz, rfl⟩
    rw [← he, lane_div_value (d := d) hg1 hg] at hmin
    exact False.elim ((Nat.not_le_of_lt (Nat.div_lt_self (positive hu R (N+x)) hg2)) hmin)
  · omega

/-- Any zero slope forces two distinct prime factors in the period.
With c the value on a flat adding lane, put a = c+R-1. The next two
positive determinants force all primes of a and of either a-1 or a+R-2
to divide T. The smaller number is more than half the larger. -/
theorem mixed_period_two_primes
    (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T) (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hflat : ∃ x, (d x).val = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ T ∧ q ∣ T ∧ p ≠ q := by
  obtain ⟨x, hx, hadd⟩ := flat_add hu hper haff hflat
  obtain ⟨hs, hv⟩ := lane_add hper haff hadd
  rw [hx, zero_add] at hs
  let a := sequence R u (N+x) + R - 1
  let y := x+1
  have ha : R ≤ a := by
    have := positive hu R (N+x)
    dsimp [a]
    omega
  have ha0 : 0 < a := by omega
  have sy : (d y).val = T := hs
  have vy : sequence R u (N+y) = N+y+2 + a := by
    rw [show N+y = N+x+1 by dsimp [y]; omega, hv]
    dsimp [a]
    omega
  have e : T * sequence R u (N+y) = (d y).val * (N+y+2) + T*a := by
    rw [vy, sy, Nat.mul_add]
  have pa (p : ℕ) (hp : p.Prime) (hp' : p ∣ a) : p ∣ T :=
    prime_support hu hper haff y (Nat.mul_pos hT ha0) e p hp (dvd_mul_of_dvd_right hp' _)
  rcases lane_trichotomy hper haff hu y with ⟨g, hg⟩ | ⟨_, _, hres⟩
  · by_cases hg1 : g = 1
    · obtain ⟨hs', hv'⟩ := lane_add hper haff (fun k => (hg k).trans hg1)
      let b := a+R-2
      have hab : a < b := by dsimp [b]; omega
      have hb : b < 2*a := by dsimp [b]; omega
      have ev : sequence R u (N+(y+1)) = 2*(N+(y+1)+2) + b := by
        rw [← Nat.add_assoc N y 1, hv', vy]
        dsimp [b]
        omega
      have eb : T * sequence R u (N+(y+1)) = (d (y+1)).val * (N+(y+1)+2) + T*b := by
        rw [ev, hs', sy]
        ring
      refine close_pair ha0 hab hb ?_
      rintro p hp (hpa | hpb)
      · exact pa p hp hpa
      · exact prime_support hu hper haff (y+1) (Nat.mul_pos hT (ha0.trans hab))
          eb p hp (dvd_mul_of_dvd_right hpb _)
    · have hgpos : 0 < g := (hg 0) ▸ Nat.gcd_pos_of_pos_right _ (by omega)
      obtain ⟨hgd, hs'⟩ := lane_div_step hper haff (by omega : 2 ≤ g) hg
      rw [sy] at hgd hs'
      have hgy := hg 0
      simp only [zero_mul, add_zero] at hgy
      have hd : g ∣ sequence R u (N+y) := hgy ▸ Nat.gcd_dvd_left _ _
      have ev : g * sequence R u (N+(y+1)) = (N+(y+1)+2) + (a-1) := by
        rw [← Nat.add_assoc N y 1, lane_div_value (d := d) hg1 hg, Nat.mul_div_cancel' hd, vy]
        omega
      have eb : T * sequence R u (N+(y+1)) =
          (d (y+1)).val * (N+(y+1)+2) + (T/g)*(a-1) := by
        rw [hs', ← Nat.mul_add, ← ev, ← Nat.mul_assoc, Nat.div_mul_cancel hgd]
      have htg : 0 < T/g := Nat.div_pos (Nat.le_of_dvd hT hgd) hgpos
      refine close_pair (a := a-1) (b := a) (by omega) (by omega) (by omega) ?_
      rintro p hp (hpb | hpa)
      · exact prime_support hu hper haff (y+1) (Nat.mul_pos htg (by omega : 0 < a-1))
          eb p hp (dvd_mul_of_dvd_right hpb _)
      · exact pa p hp hpa
  · have := Nat.mul_pos hT ha0
    omega

end A262922.MixedR

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R1

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

/-- **H1 — a single reset class, even period, and a period that is not a prime power.**

All the data of `oeis-a262922.R1.H2.R1.H2`, plus: a reset exists, all resets lie in the *same*
residue class modulo `T`, `T` is even, and `T` has two distinct prime divisors.  This is the
case the earlier split failed to isolate: the joint-reset argument shows that "at most one
reset in `ℕ`" is contradictory, so the single-excursion-per-period case really lives here. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) →
    (∀ a b, 0 < (d a).val → (d (a+1)).val = 0 →
        T * sequence R u (N+a) = (d a).val * (N+a+2) →
      0 < (d b).val → (d (b+1)).val = 0 →
        T * sequence R u (N+b) = (d b).val * (N+b+2) → a % T = b % T) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ T ∧ q ∣ T ∧ p ≠ q) →
    Even T → False

/-- **H2 — at least two reset classes, even period, and a period that is not a prime power.** -/
def H2 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ a b, a ≠ b ∧ a % T ≠ b % T ∧
      (0 < (d a).val ∧ (d (a+1)).val = 0 ∧
        T * sequence R u (N+a) = (d a).val * (N+a+2)) ∧
      (0 < (d b).val ∧ (d (b+1)).val = 0 ∧
        T * sequence R u (N+b) = (d b).val * (N+b+2))) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ T ∧ q ∣ T ∧ p ≠ q) →
    Even T → False

/-- The reduction: the two primes of `T` are *proved* (`mixed_period_two_primes`), and the
resets are split by residue class modulo `T`. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1.H2 := by
  intro h1 h2 R u T N d hR hu hT hper haff hdp hres hEven
  obtain ⟨x, y, hne, ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩⟩ := hres
  have hzero : ∃ z, (d z).val = 0 := ⟨x + 1, hx2⟩
  obtain ⟨p, q, hp, hq, hpT, hqT, hpq⟩ :=
    A262922.MixedR.mixed_period_two_primes (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
      hR hu hT hper haff hzero
  by_cases hclass : ∀ a b, 0 < (d a).val → (d (a+1)).val = 0 →
      T * sequence R u (N+a) = (d a).val * (N+a+2) →
      0 < (d b).val → (d (b+1)).val = 0 →
      T * sequence R u (N+b) = (d b).val * (N+b+2) → a % T = b % T
  · exact h1 R u T N d hR hu hT hper haff hdp ⟨x, hx1, hx2, hx3⟩ hclass
      ⟨p, q, hp, hq, hpT, hqT, hpq⟩ hEven
  · push Not at hclass
    obtain ⟨a, b, ha1, ha2, ha3, hb1, hb2, hb3, hne'⟩ := hclass
    have hneab : a ≠ b := fun h => hne' (by rw [h])
    exact h2 R u T N d hR hu hT hper haff hdp
      ⟨a, b, hneab, hne', ⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩⟩
      ⟨p, q, hp, hq, hpT, hqT, hpq⟩ hEven

end OMA.R_oeis_a262922_R1_H2_R1_H2_R1
