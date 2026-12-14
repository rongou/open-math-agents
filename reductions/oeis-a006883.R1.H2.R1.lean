import OMAReductions.R_oeis_a006883_R1

/-!
Reduction `oeis-a006883.R1.H2.R1` of `oeis-a006883.R1.H2`.

Strengthens `OMA.R_oeis_a006883_R1.H2` (value half of Artin's conjecture for base 10) by:
1. Proving unconditionally via quadratic reciprocity (`legendreSym.quadratic_reciprocity` and
   `ZMod.exists_sq_eq_two_iff`) that `10` is a quadratic residue mod `p` for all primes
   `p % 40 ∈ {1, 3, 9, 13, 27, 31, 37, 39}` (`50%` of all primes), ruling out `LongPeriodPrime p`.
2. Expressing `primeProportion` purely over `{2} ∪ {p | p % 40 ∈ {7, 11, 17, 19, 21, 23, 29, 33}}`
   and splitting the value claim across lower bound `H1` (`Artin ≤ x`) and upper bound `H2` (`x ≤ Artin`).
-/

namespace OMA.R_oeis_a006883_R1_H2_R1

open Filter OMA.S_oeis_a006883
open scoped Topology BigOperators

private lemma leg5_eq_one_of_14 [Fact (Nat.Prime 5)] (a : ℕ) (ha : a = 1 ∨ a = 4) :
    legendreSym 5 (a : ℤ) = 1 := by
  rcases ha with rfl | rfl
  · rw [legendreSym.eq_one_iff 5 (by intro h; have := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 5).mp h; omega)]
    exact ⟨1, by norm_num⟩
  · rw [legendreSym.eq_one_iff 5 (by intro h; have := (ZMod.intCast_zmod_eq_zero_iff_dvd 4 5).mp h; omega)]
    exact ⟨2, by norm_num⟩

private lemma leg5_not_sq_2 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨y, hy⟩
  fin_cases y <;> exact absurd hy (by decide)

private lemma leg5_not_sq_3 : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨y, hy⟩
  fin_cases y <;> exact absurd hy (by decide)

private lemma leg5_eq_neg_one_of_23 [Fact (Nat.Prime 5)] (a : ℕ) (ha : a = 2 ∨ a = 3) :
    legendreSym 5 (a : ℤ) = -1 := by
  rcases ha with rfl | rfl <;> rw [legendreSym.eq_neg_one_iff 5]
  · intro h; exact leg5_not_sq_2 (by simpa using h)
  · intro h; exact leg5_not_sq_3 (by simpa using h)

private lemma longPeriod_mod40 {p : ℕ} (hp : LongPeriodPrime p) :
    p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19, 21, 23, 29, 33] : List ℕ) := by
  rcases hp with ⟨hp_pr, rfl | ⟨hcop, hord⟩⟩
  · exact Or.inl rfl
  · right
    have hp2 : p ≠ 2 := by
      intro h; subst h; revert hcop; decide
    have hp5 : p ≠ 5 := by
      intro h; subst h; revert hcop; decide
    have hp3 : p ≠ 3 := by
      intro h; subst h
      have h1 : (10 : ZMod 3) ^ 1 = 1 := by decide
      have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h1)
      omega
    have h2n : p % 2 = 1 := by
      rcases hp_pr.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    have h5n : p % 5 ≠ 0 := by
      intro h
      have h5d : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
      have h51 : 5 ∣ Nat.gcd p 10 := Nat.dvd_gcd h5d (by decide)
      rw [hcop.gcd_eq_one] at h51
      omega
    by_contra hnot
    have hp_gt5 : 5 < p := by
      have := hp_pr.two_le
      omega
    have hcases :
        ((p % 8 = 1 ∨ p % 8 = 7) ∧ (p % 5 = 1 ∨ p % 5 = 4)) ∨
        ((p % 8 = 3 ∨ p % 8 = 5) ∧ (p % 5 = 2 ∨ p % 5 = 3)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
      omega
    have h10_pow : (10 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      have : Fact p.Prime := ⟨hp_pr⟩
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h2nz : ((2 : ℤ) : ZMod p) ≠ 0 := by
        intro h
        have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
        have hd' : p ∣ 2 := by exact_mod_cast hd
        have hle := Nat.le_of_dvd (by decide) hd'
        omega
      have h10nz : ((10 : ℤ) : ZMod p) ≠ 0 := by
        intro h
        have hd : (p : ℤ) ∣ 10 := (ZMod.intCast_zmod_eq_zero_iff_dvd 10 p).mp h
        have hd' : p ∣ 2 * 5 := by exact_mod_cast hd
        rcases hp_pr.dvd_mul.mp hd' with hd2 | hd5
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp hd2)
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp hd5)
      have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : 5 ≠ 2) hp5
      have hpow2 : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
        rw [show 5 / 2 = 2 by decide]
        exact Even.neg_one_pow ⟨p / 2, by ring⟩
      rw [hpow2] at hqr
      have hqr' : legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ) = 1 := hqr
      have hp5nz : ((p : ℤ) : ZMod 5) ≠ 0 := by
        intro h
        have hd : (5 : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p 5).mp h
        have hd' : 5 ∣ p := by exact_mod_cast hd
        exact h5n (Nat.mod_eq_zero_of_dvd hd')
      have h5sq : legendreSym 5 (p : ℤ) ^ 2 = 1 := legendreSym.sq_one 5 hp5nz
      have hleg5 : legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) := by
        calc legendreSym p (5 : ℤ)
            = legendreSym 5 (p : ℤ) ^ 2 * legendreSym p (5 : ℤ) := by rw [h5sq, one_mul]
          _ = legendreSym 5 (p : ℤ) * (legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ)) := by ring
          _ = legendreSym 5 (p : ℤ) := by rw [hqr', mul_one]
      have hleg5_mod : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
        rw [legendreSym.mod 5 (p : ℤ)]
        norm_cast
      have hleg10 : legendreSym p (10 : ℤ) = 1 := by
        rw [show (10 : ℤ) = 2 * 5 by norm_num, legendreSym.mul, hleg5, hleg5_mod]
        rcases hcases with ⟨h8, h5⟩ | ⟨h8, h5⟩
        · have h2_eq : legendreSym p (2 : ℤ) = 1 := by
            rw [legendreSym.eq_one_iff p h2nz]
            have hsq := (ZMod.exists_sq_eq_two_iff hp2).mpr h8
            simpa using hsq
          have h5_eq : legendreSym 5 ((p % 5 : ℕ) : ℤ) = 1 := leg5_eq_one_of_14 (p % 5) h5
          rw [h2_eq, h5_eq, mul_one]
        · have h2_eq : legendreSym p (2 : ℤ) = -1 := by
            rw [legendreSym.eq_neg_one_iff p]
            intro hsq
            have hsq' : IsSquare (2 : ZMod p) := by simpa using hsq
            have h8' := (ZMod.exists_sq_eq_two_iff hp2).mp hsq'
            omega
          have h5_eq : legendreSym 5 ((p % 5 : ℕ) : ℤ) = -1 := leg5_eq_neg_one_of_23 (p % 5) h5
          rw [h2_eq, h5_eq]; norm_num
      have hsq10 : IsSquare ((10 : ℤ) : ZMod p) := (legendreSym.eq_one_iff p h10nz).mp hleg10
      rcases hsq10 with ⟨c, hc⟩
      have hcnz : c ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hc
        exact h10nz hc
      have hexp : 2 * ((p - 1) / 2) = p - 1 := by clear * - h2n hp_gt5; omega
      have hc_flt : c ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hcnz
      have hpow : (c * c) ^ ((p - 1) / 2) = 1 := by
        rw [← sq, ← pow_mul, hexp, hc_flt]
      rw [← hc] at hpow
      simpa using hpow
    have hdvd := orderOf_dvd_of_pow_eq_one h10_pow
    have hle := Nat.le_of_dvd (by clear * - hp_gt5; omega) hdvd
    clear * - hle hord hp_gt5; omega

private lemma primeProportion_split (n : ℕ) :
    primeProportion n =
      (by classical
        let s := Finset.range (n + 1)
        exact ((s.filter (fun p => LongPeriodPrime p ∧
          (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ)))).card : ℝ) /
          ((s.filter Nat.Prime).card : ℝ)) +
      (by classical
        let s := Finset.range (n + 1)
        exact ((s.filter (fun p => LongPeriodPrime p ∧
          p % 40 ∈ ([21, 23, 29, 33] : List ℕ))).card : ℝ) /
          ((s.filter Nat.Prime).card : ℝ)) := by
  classical
  dsimp only [primeProportion]
  let s := Finset.range (n + 1)
  let P1 (p : ℕ) : Prop := LongPeriodPrime p ∧ (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ))
  let P2 (p : ℕ) : Prop := LongPeriodPrime p ∧ p % 40 ∈ ([21, 23, 29, 33] : List ℕ)
  have hdisj : Disjoint (s.filter P1) (s.filter P2) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    simp only [P1, P2, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1.2 with rfl | h1m <;> omega
  have hunion : s.filter LongPeriodPrime = s.filter P1 ∪ s.filter P2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, P1, P2]
    constructor
    · intro ⟨hps, hlp⟩
      rcases longPeriod_mod40 hlp with rfl | hm
      · exact Or.inl ⟨hps, hlp, Or.inl rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h7 | h11 | h17 | h19 | h21 | h23 | h29 | h33
        · exact Or.inl ⟨hps, hlp, Or.inr (by simp [h7])⟩
        · exact Or.inl ⟨hps, hlp, Or.inr (by simp [h11])⟩
        · exact Or.inl ⟨hps, hlp, Or.inr (by simp [h17])⟩
        · exact Or.inl ⟨hps, hlp, Or.inr (by simp [h19])⟩
        · exact Or.inr ⟨hps, hlp, by simp [h21]⟩
        · exact Or.inr ⟨hps, hlp, by simp [h23]⟩
        · exact Or.inr ⟨hps, hlp, by simp [h29]⟩
        · exact Or.inr ⟨hps, hlp, by simp [h33]⟩
    · rintro (⟨hps, hlp, _⟩ | ⟨hps, hlp, _⟩) <;> exact ⟨hps, hlp⟩
  have hcard : (s.filter LongPeriodPrime).card = (s.filter P1).card + (s.filter P2).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change ((s.filter LongPeriodPrime).card : ℝ) / ((s.filter Nat.Prime).card : ℝ) =
    ((s.filter P1).card : ℝ) / ((s.filter Nat.Prime).card : ℝ) +
    ((s.filter P2).card : ℝ) / ((s.filter Nat.Prime).card : ℝ)
  rw [hcard, Nat.cast_add, add_div]

def H1 : Prop :=
  let f (n : ℕ) : ℝ :=
    (by classical
       let s := Finset.range (n + 1)
       exact ((s.filter (fun p => LongPeriodPrime p ∧
         (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ)))).card : ℝ) /
         ((s.filter Nat.Prime).card : ℝ)) +
    (by classical
       let s := Finset.range (n + 1)
       exact ((s.filter (fun p => LongPeriodPrime p ∧
         p % 40 ∈ ([21, 23, 29, 33] : List ℕ))).card : ℝ) /
         ((s.filter Nat.Prime).card : ℝ))
  ∀ x : ℝ, Tendsto f atTop (𝓝 x) →
    ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) ≤ x

def H2 : Prop :=
  let f (n : ℕ) : ℝ :=
    (by classical
       let s := Finset.range (n + 1)
       exact ((s.filter (fun p => LongPeriodPrime p ∧
         (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ)))).card : ℝ) /
         ((s.filter Nat.Prime).card : ℝ)) +
    (by classical
       let s := Finset.range (n + 1)
       exact ((s.filter (fun p => LongPeriodPrime p ∧
         p % 40 ∈ ([21, 23, 29, 33] : List ℕ))).card : ℝ) /
         ((s.filter Nat.Prime).card : ℝ))
  ∀ x : ℝ, Tendsto f atTop (𝓝 x) →
    x ≤ ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))

theorem main : H1 → H2 → OMA.R_oeis_a006883_R1.H2 := by
  intro h1 h2 x hx
  have hx' : Tendsto (fun n : ℕ =>
      (by classical
         let s := Finset.range (n + 1)
         exact ((s.filter (fun p => LongPeriodPrime p ∧
           (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ)))).card : ℝ) /
           ((s.filter Nat.Prime).card : ℝ)) +
      (by classical
         let s := Finset.range (n + 1)
         exact ((s.filter (fun p => LongPeriodPrime p ∧
           p % 40 ∈ ([21, 23, 29, 33] : List ℕ))).card : ℝ) /
           ((s.filter Nat.Prime).card : ℝ))) atTop (𝓝 x) :=
    hx.congr' (Eventually.of_forall (fun n => primeProportion_split n))
  exact le_antisymm (h2 x hx') (h1 x hx')

end OMA.R_oeis_a006883_R1_H2_R1
