import OMAReductions.R_oeis_a332786_R1

/-!
For A332786, a fixed precision of six digits on successive prime powers
reduces all exponents to one test on the prime itself. In particular any
counterexample on the tower already gives a counterexample at the square.
The reduction builds on the statement by @timehub-uk and R1 by @parton69.
-/
namespace OMA.R_oeis_a332786_R1_H1_R2
open OMA.S_oeis_a332786

private theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))

private theorem transfer {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hd : x-y = 0 ∨ 6 ≤ padicValRat p (x-y))
    (hx : x = 0 ∨ 6 ≤ padicValRat p x) : y = 0 ∨ 6 ≤ padicValRat p y := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases hd with hd|hd
  · rwa [← sub_eq_zero.mp hd]
  rcases hx with rfl|hx
  · right
    simpa using hd
  by_cases hy : y=0
  · exact Or.inl hy
  right
  have hh : -(x-y)+x = y := by ring
  have hmin := padicValRat.min_le_padicValRat_add (p:=p) (show -(x-y)+x ≠ 0 by rw [hh]; exact hy)
  rw [hh,padicValRat.neg] at hmin
  exact (le_min hd hx).trans hmin

/-- Only precision six is needed, even high up the tower.
The zero alternative accounts for the convention padicValRat p 0 = 0. -/
def H1 : Prop := ∀ p i : ℕ, p.Prime → 5 ≤ p → 1 ≤ i →
  let f := fun n : ℕ => (n : ℚ) *
    ((-1 / n : ℚ) + ∑ j ∈ Finset.Icc 1 n, (2:ℚ)^(j-1) / j)
  let d := f (p^(i+1)) - f (p^i)
  d = 0 ∨ 6 ≤ padicValRat p d

/-- A single test per prime, with no free exponent. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ)^5 ∣ a p

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1.H1 := by
  intro step fifth p e hp hp5 he h
  let s := fun n : ℕ => (-1 / n : ℚ) + ∑ j ∈ Finset.Icc 1 n, (2:ℚ)^(j-1) / j
  let f := fun n : ℕ => (n:ℚ) * s n
  let good := fun n : ℕ => f n = 0 ∨ 6 ≤ padicValRat p (f n)
  have down : ∀ i : ℕ, 1 ≤ i → good (p^i) → good (p^1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun g => g
    | succ i hi ih =>
      intro g
      apply ih
      exact transfer (x:=f (p^(i+1))) (y:=f (p^i)) hp (step p i hp hp5 hi) g
  rw [Nat.cast_pow, ← pow_mul] at h
  have htest := (scale_test (e:=e) hp (by omega : 0 < e*2) (s (p^e))).mp h
  have hg : good (p^e) := by
    unfold good f
    rw [Nat.cast_pow]
    rcases htest with hz|hv
    · exact Or.inl hz
    · exact Or.inr (by omega)
  have hp1 := down e (by omega) hg
  rw [pow_one] at hp1
  apply fifth p hp hp5
  apply (scale_test (e:=1) hp (by decide : 0 < 5) (s p)).mpr
  rw [pow_one]
  exact hp1
end OMA.R_oeis_a332786_R1_H1_R2
