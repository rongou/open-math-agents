import OMAReductions.R_oeis_a330718_R1
import Mathlib

/-!
A330718, mixed composites. Reduction by the three certified prefix classifications.
OEIS statement formalized by @LAPRAI: https://oeis.org/A330718
Parent reduction: https://github.com/lefttosolve2/open-math-agents/pull/249988
The first obligation states the complete lists for divisibility by 3, 19, and 53.
For multiples of 3 the only mixed candidate is 321, where 107 witnesses the
conclusion. For 19 and 53 the prime itself witnesses it. The other obligation
only involves integers divisible by none of the three primes.
-/

namespace OMA.R_oeis_a330718_R1_H3_R1
open OMA.S_oeis_a330718

private theorem cofactor {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (pn : p∣n) (hn : 3<n)
    (mixed : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣n ∧ s∣n)
    (test : ∀ m : ℕ, 0 < m → (p:ℤ)∣a m → m=1 ∨ p∣m) :
    ∃ p e m : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ ¬ p∣m ∧ n=p^e*m ∧ ¬ (p:ℤ)^3∣a m := by
  obtain ⟨e,m,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
  have he : 0<e := by
    by_contra! h
    have hz : e=0 := by omega
    rw [hz,pow_zero,one_mul] at eq
    exact nd (eq ▸ pn)
  have m0 : 0 < m := by
    by_contra! h
    have hz : m=0 := by omega
    simp [hz] at eq
    omega
  have m1 : m≠1 := by
    intro h
    rw [h,mul_one] at eq
    obtain ⟨r,s,hr,hs,rs,rn,sn⟩ := mixed
    rw [eq] at rn sn
    exact rs (((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow rn)).trans
      ((Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow sn)).symm)
  exact ⟨p,e,m,hp,h5,he,nd,eq,fun pass =>
    (test m m0 ((dvd_pow_self _ (by decide : (3:ℕ)≠0)).trans pass)).elim m1 nd⟩

/-- Complete positive-index classifications for the three numerator divisors. -/
def H1 : Prop := ∀ n : ℕ, 0<n →
  ((3:ℤ) ∣ a n ↔ n ∈ ([1,3,10,11,32,34,35,98,104,106,107,314,321,944,2834,8504] : List ℕ)) ∧
  ((19:ℤ) ∣ a n ↔ n ∈ ([1,19,361] : List ℕ)) ∧
  ((53:ℤ) ∣ a n ↔ n ∈ ([1,53,2809] : List ℕ))

/-- The remaining mixed composites have no factor among 3, 19 and 53. -/
def H2 : Prop := ∀ n : ℕ, 3<n → Odd n → ¬3∣n → ¬19∣n → ¬53∣n →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣n ∧ q∣n) →
  ∃ p e m : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ ¬p∣m ∧ n=p^e*m ∧ ¬((p:ℤ)^3 ∣ a m)

theorem main : H1 → H2 → OMA.R_oeis_a330718_R1.H3 := by
  intro lists rest n hn odd mixed hthree
  by_cases d3 : 3∣n
  · have hn' := ((lists n (by omega)).1).mp (hthree d3)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
    have h : n=321 := by omega
    subst n
    exact ⟨107,1,3,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  by_cases d19 : 19∣n
  · apply cofactor (p:=19) (by decide) (by decide) d19 hn mixed
    intro m hm pass
    have h := ((lists m hm).2.1).mp pass
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide
  by_cases d53 : 53∣n
  · apply cofactor (p:=53) (by decide) (by decide) d53 hn mixed
    intro m hm pass
    have h := ((lists m hm).2.2).mp pass
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide
  exact rest n hn odd d3 d19 d53 mixed

end OMA.R_oeis_a330718_R1_H3_R1
