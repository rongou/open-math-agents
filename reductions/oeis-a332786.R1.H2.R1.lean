import OMAReductions.R_oeis_a332786_R1

/-!
A332786, mixed composites. A local descent removes one prime factor
from the index while increasing the required numerator exponent by one.
The first input is an arithmetic supercongruence, the second tests only
proper divisors of the candidate. R1 is due to @parton69.
-/
namespace OMA.R_oeis_a332786_R1_H2_R1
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

private theorem transfer {p : ℕ} (k : ℤ) (hp : p.Prime) {x y : ℚ}
    (hd : x-y = 0 ∨ k ≤ padicValRat p (x-y))
    (hx : x = 0 ∨ k ≤ padicValRat p x) : y = 0 ∨ k ≤ padicValRat p y := by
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

/-- The supercongruence after division by the prime-to-p cofactor m. -/
def H1 : Prop := ∀ p e m : ℕ, p.Prime → 5 ≤ p → 1 < m → ¬ p ∣ m →
  let f := fun j : ℕ => (p : ℚ)^j *
    ((-1 / (p^j*m : ℕ) : ℚ) + ∑ i ∈ Finset.Icc 1 (p^j*m), (2:ℚ)^(i-1) / i)
  let d := f (e+1) - f e
  d = 0 ∨ 3*((e:ℤ)+1) ≤ padicValRat p d

/-- Only numerators at proper divisors n/p occur in this obstruction. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → ¬ 2 ∣ n → ¬ 3 ∣ n →
  (¬ ∃ p e : ℕ, p.Prime ∧ n = p^e) →
  ∃ p e m : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧
    ¬ (p : ℤ)^(2*e+3) ∣ a (p^e*m)

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1.H2 := by
  intro step obstruction n hn hcomp h2 h3 hmix hb
  obtain ⟨p,e,m,hp,h5,hm,hpm,hnp,hlow⟩ := obstruction n hn hcomp h2 h3 hmix
  let s := fun j : ℕ =>
    (-1 / (p^j*m : ℕ) : ℚ) + ∑ i ∈ Finset.Icc 1 (p^j*m), (2:ℚ)^(i-1) / i
  have hd : (p:ℤ)^(e+1) ∣ (n:ℤ) := by
    rw [hnp,Nat.cast_mul,Nat.cast_pow]
    exact dvd_mul_right _ _
  have hx := (pow_dvd_pow_of_dvd hd 2).trans hb
  rw [← pow_mul, hnp] at hx
  have hu := (scale_test (e:=e+1) hp (by omega : 0 < (e+1)*2) (s (e+1))).mp hx
  apply hlow
  apply (scale_test (e:=e) hp (by omega : 0 < 2*e+3) (s e)).mpr
  rw [show (e:ℤ)+((2*e+3:ℕ):ℤ) = 3*((e:ℤ)+1) by omega]
  apply transfer (x:=(p:ℚ)^(e+1)*s (e+1)) _ hp (step p e m hp h5 hm hpm)
  rcases hu with hz|hv
  · exact Or.inl hz
  · exact Or.inr (by omega)
end OMA.R_oeis_a332786_R1_H2_R1
