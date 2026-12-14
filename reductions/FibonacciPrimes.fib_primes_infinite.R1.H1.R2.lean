import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1
import Mathlib
import Mathlib.FieldTheory.Finite.Basic

/-!
# A half-index order test for Fibonacci primes

For odd n ≥ 5 write k = n / 4 (integer division), N = F_n and
L = F_(2k) + F_(2k+2), the Lucas number of index 2k+1.
Cassini gives N-1 = L times F_(2k) or F_(2k+2), and N < L².

Every prime N admits a unit of order L. Such a unit excludes N = pq
for primes p and q, even when p = q. For distinct primes, Frobenius
and x^(pq) = x force x^p = x in both residue fields. Thus L divides
p-1, and also q-1, contradicting N < L². The square case uses Euler.

The two open estimates ask for infinitely many order witnesses and
only finitely many indices with the weaker totient divisibility and
a factorization into three nontrivial factors. Neither estimate is
asserted here. The second may be stronger than needed.
-/

open Nat

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2

lemma order_totient {N L : ℕ} (hN : 0 < N)
    (w : ∃ x : (ZMod N)ˣ, orderOf x = L) : L ∣ N.totient := by
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨x, rfl⟩ := w
  rw [← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

lemma order_factor {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : L ∣ p*q-1) (w : ∃ x : (ZMod (p*q))ˣ, orderOf x = L) : L ∣ p-1 := by
  have hpos := Nat.mul_pos hp.pos hq.pos
  have e : p*q-1+1 = p*q := by omega
  by_cases he : p = q
  · subst q
    have t := order_totient hpos w
    rw [← sq, Nat.totient_prime_pow hp (by decide : 0 < 2)] at t
    have c : Nat.Coprime (p*p-1) (p*p) := by
      conv => rhs; rw [← e]
      rw [Nat.coprime_self_add_right]
      simp
    exact ((c.of_dvd_left hd).of_dvd_right (dvd_mul_right p p)).dvd_of_dvd_mul_left
      (by simpa using t)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, rfl⟩ := w
  have hpow : x^(p*q) = x := by
    calc
      _ = x^(p*q-1+1) := congrArg (fun i : ℕ => x^i) e.symm
      _ = x := by rw [pow_succ, orderOf_dvd_iff_pow_eq_one.mp hd, one_mul]
  let g := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr he)
  have heq : x^p = x := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    apply g.injective
    rw [map_pow]
    apply Prod.ext
    · exact ZMod.pow_card _
    · have h := congrArg (fun u : (ZMod (p*q))ˣ => (g u.val).2) hpow
      simp only [Units.val_pow_eq_pow_val, map_pow, pow_mul] at h
      change ((g x.val ^ p).2)^q = _ at h
      rw [ZMod.pow_card] at h
      exact h
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply mul_right_cancel (b := x)
  rw [← pow_succ, Nat.sub_add_cancel hp.pos, one_mul, heq]

lemma not_semiprime {N L p q : ℕ} (hd : L ∣ N-1) (hl : N < L^2)
    (w : ∃ x : (ZMod N)ˣ, orderOf x = L) (hp : p.Prime) (hq : q.Prime) :
    p*q ≠ N := by
  rintro rfl
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (order_factor hp hq hd w)
  rw [mul_comm p q] at hd w
  have v := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (order_factor hq hp hd w)
  rw [sq] at hl
  exact hl.not_ge (Nat.mul_le_mul (by omega) (by omega))

lemma even_cassini (k : ℕ) :
    (fib (2*k+1))^2 = (fib (2*k))^2 + fib (2*k) * fib (2*k+1) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, show 2*k+2+1 = 2*k+1+2 by omega, fib_add_two, fib_add_two (n := 2*k)]
    nlinarith

lemma lucas_test (n : ℕ) (ho : Odd n) (hn : 5 ≤ n) :
    let L := fib (2*(n/4)) + fib (2*(n/4)+2)
    L ∣ fib n - 1 ∧ fib n < L^2 := by
  dsimp only
  generalize he : n/4 = k
  obtain ⟨m, hm⟩ := ho
  have ha := fib_pos.mpr (show 0 < 2*k by omega)
  have hb := fib_pos.mpr (show 0 < 2*k+1 by omega)
  have hc := even_cassini k
  rcases show n = 2*(2*k)+1 ∨ n = 2*(2*k+1)+1 by omega with rfl | rfl
  · rw [fib_two_mul_add_one, fib_add_two (n := 2*k)]
    constructor
    · refine ⟨fib (2*k), ?_⟩
      apply Nat.sub_eq_of_eq_add
      nlinarith
    · nlinarith
  · rw [fib_two_mul_add_one, show 2*k+1+1 = 2*k+2 by omega, fib_add_two (n := 2*k)]
    constructor
    · refine ⟨fib (2*k)+fib (2*k+1), ?_⟩
      apply Nat.sub_eq_of_eq_add
      nlinarith
    · nlinarith

-- The order requirement is necessary for prime Fibonacci numbers.
lemma prime_witness {N L : ℕ} (h : N.Prime) (hd : L ∣ N-1) :
    ∃ x : (ZMod N)ˣ, orderOf x = L := by
  let _ : Fact N.Prime := ⟨h⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod N)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime h] at hg
  exact ⟨_, orderOf_pow_orderOf_div (x := g) (by rw [hg]; exact (Nat.sub_pos_of_lt h.one_lt).ne')
    (by rw [hg]; exact hd)⟩

lemma split_factor {N : ℕ} (hn : 2 ≤ N) (hc : ¬ N.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a*b = N := by
  obtain ⟨a,b,ha,hb,h⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  refine ⟨a,b,?_,?_,h⟩
  · by_contra! h'
    interval_cases a <;> simp_all
  · by_contra! h'
    interval_cases b <;> simp_all

def H1 : Prop :=
  {n : ℕ | n.Prime ∧ Odd n ∧
    ∃ x : (ZMod (fib n))ˣ, orderOf x = fib (2*(n/4)) + fib (2*(n/4)+2)}.Infinite

def H2 : Prop :=
  {n : ℕ | n.Prime ∧ Odd n ∧
    (fib (2*(n/4)) + fib (2*(n/4)+2)) ∣ (fib n).totient ∧
    ∃ a b c : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ a*b*c = fib n}.Finite

theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_R1.H1 := by
  intro many few
  unfold H1 at many
  unfold H2 at few
  obtain ⟨B,hB⟩ := few.bddAbove
  apply Set.infinite_iff_exists_gt.mpr
  intro A
  obtain ⟨n,⟨hp,ho,w⟩,hn⟩ := many.exists_gt (A+B+4)
  refine ⟨n,?_,by omega⟩
  change (fib n).Prime
  have hn' : 2 ≤ fib n := le_trans (show 2 ≤ fib 3 by decide) (fib_mono (by omega))
  obtain ⟨hd,hl⟩ := lucas_test n ho (by omega)
  by_contra hc
  obtain ⟨a,b,ha,hb,hab⟩ := split_factor hn' hc
  suffices n ≤ B by omega
  apply hB
  refine ⟨hp,ho,order_totient (by omega) w,?_⟩
  by_cases pa : a.Prime
  · have nb : ¬ b.Prime := fun pb => not_semiprime hd hl w pa pb hab
    obtain ⟨u,v,hu,hv,he⟩ := split_factor hb nb
    exact ⟨a,u,v,ha,hu,hv,by rw [mul_assoc, he, hab]⟩
  · obtain ⟨u,v,hu,hv,he⟩ := split_factor ha pa
    exact ⟨u,v,b,hu,hv,hb,by rw [he, hab]⟩

end OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2
