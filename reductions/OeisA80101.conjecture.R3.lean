import FormalConjectures.OEIS.«80101»

/-! # Reduction to prime separation of triples of composite powers -/

namespace OMA.R_OeisA80101_conjecture_R3

open OeisA80101

private theorem sameBaseSeparated {p i j : ℕ} (hp : p.Prime) (h : p^i < p^j) :
    2 * p^i ≤ p^j := by
  have hij : i < j := by
    by_contra! hji
    exact h.not_ge (pow_le_pow_right₀ hp.one_le hji)
  calc
    2 * p^i ≤ p * p^i := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(i+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ p^j := pow_le_pow_right₀ hp.one_le hij

private theorem threeOrdered {s : Finset ℕ} (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hac with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hbc with h₃ | h₃ <;>
    first | exact ⟨_,ha,_,hb,_,hc,h₁,h₃⟩ | exact ⟨_,ha,_,hc,_,hb,h₂,h₃⟩
          | exact ⟨_,hb,_,ha,_,hc,h₁,h₂⟩ | exact ⟨_,hb,_,hc,_,ha,h₃,h₂⟩
          | exact ⟨_,hc,_,ha,_,hb,h₂,h₁⟩ | exact ⟨_,hc,_,hb,_,ha,h₃,h₁⟩

/-- Three powers of distinct odd primes in a single open binary interval. -/
def H1 : Prop :=
  ∀ p q r i j k d : ℕ, p.Prime → q.Prime → r.Prime →
    p ≠ 2 → q ≠ 2 → r ≠ 2 → p ≠ q → p ≠ r → q ≠ r →
    2 ≤ i → 2 ≤ j → 2 ≤ k → 2^d < p^i → p^i < q^j → q^j < r^k →
    r^k < 2^(d+1) → ∃ t : ℕ, t.Prime ∧ p^i < t ∧ t < r^k

/-- A power of two together with two powers of distinct odd primes, whose
largest and smallest values differ by a factor less than two. -/
def H2 : Prop :=
  ∀ p q i j d : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
    2 ≤ i → 2 ≤ j → 2 ≤ d → p^i < q^j →
    max (q^j) (2^d) < 2 * min (p^i) (2^d) →
    ∃ t : ℕ, t.Prime ∧ min (p^i) (2^d) < t ∧ t < max (q^j) (2^d)

theorem conjecture_of_prime_separation
    (hsep : ∀ p q r i j k : ℕ, p.Prime → q.Prime → r.Prime →
      p ≠ q → p ≠ r → q ≠ r → 2 ≤ i → 2 ≤ j → 2 ≤ k →
      p^i < q^j → q^j < r^k → r^k < 2 * p^i →
      ∃ t : ℕ, t.Prime ∧ p^i < t ∧ t < r^k) (n : ℕ) : a n ≤ 2 := by
  classical
  cases n with
  | zero => simp [a]
  | succ n =>
    simp only [a, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := threeOrdered h
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx hy hz
    let L := Nat.nth Nat.Prime n
    let U := Nat.nth Nat.Prime (n+1)
    have hcomp {v : ℕ} (hv : L < v ∧ v < U) (hv' : IsPrimePow v) :
        ∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ p^i = v := by
      obtain ⟨p,i,hp,hi,he⟩ := (isPrimePow_nat_iff v).mp hv'
      refine ⟨p,i,hp,?_,he⟩
      by_contra! hsmall
      have : i = 1 := by omega
      rw [this, pow_one] at he
      exact hv.1.not_ge (Nat.le_nth_of_lt_nth_succ hv.2 (he ▸ hp))
    obtain ⟨p,i,hp,hi,rfl⟩ := hcomp hx.1 hx.2
    obtain ⟨q,j,hq,hj,rfl⟩ := hcomp hy.1 hy.2
    obtain ⟨r,k,hr,hk,rfl⟩ := hcomp hz.1 hz.2
    obtain ⟨t,ht,hLt,htL⟩ := Nat.exists_prime_lt_and_le_two_mul L (Nat.prime_nth_prime n).ne_zero
    have hUL : U ≤ 2 * L := by
      by_contra! hh
      exact hLt.not_ge (Nat.le_nth_of_lt_nth_succ (htL.trans_lt hh) ht)
    have hLx : L < p^i := hx.1.1
    have hzU : r^k < U := hz.1.2
    have hxz : r^k < 2 * p^i := by omega
    have hpq : p ≠ q := by
      rintro rfl
      have := sameBaseSeparated hp hxy
      omega
    have hpr : p ≠ r := by
      rintro rfl
      exact hxz.not_ge (sameBaseSeparated hp (hxy.trans hyz))
    have hqr : q ≠ r := by
      rintro rfl
      have := sameBaseSeparated hq hyz
      omega
    obtain ⟨s,hs,hxs,hsz⟩ := hsep p q r i j k hp hq hr hpq hpr hqr hi hj hk hxy hyz hxz
    exact (hLx.trans hxs).not_ge (Nat.le_nth_of_lt_nth_succ (hsz.trans hzU) hs)

theorem main : H1 → H2 → type_of% @OeisA80101.conjecture := by
  intro ho he
  apply conjecture_of_prime_separation
  intro p q r i j k hp hq hr hpq hpr hqr hi hj hk hxy hyz hxz
  by_cases hbin : ∃ d : ℕ, p^i ≤ 2^d ∧ 2^d ≤ r^k
  · obtain ⟨d,hd,hD⟩ := hbin
    have hd2 : 2 ≤ d := by
      have hp2 := hp.two_le
      have hlow := pow_le_pow_right₀ hp.one_le hi
      have hfour : 4 ≤ p^2 := by nlinarith
      by_contra! hh
      interval_cases d <;> norm_num at hd <;> omega
    have pick {a b m n : ℕ} (ha : a.Prime) (hb : b.Prime)
        (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hab : a ≠ b)
        (hm : 2 ≤ m) (hn : 2 ≤ n)
        (h₁ : p^i ≤ a^m) (h₂ : a^m < b^n) (h₃ : b^n ≤ r^k) :
        ∃ t : ℕ, t.Prime ∧ p^i < t ∧ t < r^k := by
      have hlo : p^i ≤ min (a^m) (2^d) := le_min h₁ hd
      have hhi : max (b^n) (2^d) ≤ r^k := max_le h₃ hD
      obtain ⟨t,ht,hl,hu⟩ := he a b m n d ha hb ha2 hb2 hab hm hn hd2 h₂ (by omega)
      exact ⟨t,ht,hlo.trans_lt hl,hu.trans_le hhi⟩
    by_cases hp2 : p = 2
    · exact pick hq hr (by omega) (by omega) hqr hj hk hxy.le hyz le_rfl
    by_cases hq2 : q = 2
    · exact pick hp hr hp2 (by omega) hpr hi hk le_rfl (hxy.trans hyz) le_rfl
    exact pick hp hq hp2 hq2 hpq hi hj le_rfl hxy hyz.le
  · have oddBase {a m : ℕ} (hl : p^i ≤ a^m) (hu : a^m ≤ r^k) : a ≠ 2 := by
      rintro rfl
      exact hbin ⟨m,hl,hu⟩
    let d := Nat.log 2 (p^i)
    have hlow : 2^d ≤ p^i := Nat.pow_log_le_self 2 (pow_ne_zero _ hp.ne_zero)
    have hupp : p^i < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hstart : 2^d < p^i := lt_of_le_of_ne hlow fun e =>
      hbin ⟨d,e.ge,e.le.trans (hxy.trans hyz).le⟩
    have hend : r^k < 2^(d+1) := lt_of_not_ge fun h =>
      hbin ⟨d+1,hupp.le,h⟩
    exact ho p q r i j k d hp hq hr
      (oddBase le_rfl (hxy.trans hyz).le) (oddBase hxy.le hyz.le)
      (oddBase (hxy.trans hyz).le le_rfl) hpq hpr hqr hi hj hk hstart hxy hyz hend

end OMA.R_OeisA80101_conjecture_R3
