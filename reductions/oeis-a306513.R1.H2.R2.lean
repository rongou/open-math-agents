import OMAReductions.R_oeis_a306513_R1
import Mathlib

/-!
# Coprime totient pairs from two binary Goldbach sums
Credit: @ordinarybob. Ordinary Goldbach through 2n+2 suffices. No strengthened
form that requires unequal primes is assumed. The range confirmed by
Oliveira e Silva, Herzog and Pardi, Math. Comp. 83 (2014), 2033--2060,
thus applies through n=2*10^18-1. Their computation is external to this
Lean proof. Here the kernel checks the finite-range logical implication.
-/
namespace OMA.R_oeis_a306513_R1_H2_R2

lemma primes_coprime {p q : ℕ} (P : p.Prime) (Q : q.Prime) (ne : p≠q) : p.Coprime q := by
  apply P.coprime_iff_not_dvd.mpr
  intro d
  rcases (Nat.dvd_prime Q).mp d with one | eq
  · exact P.ne_one one
  · exact ne eq

lemma upper_pair {n p q : ℕ} (P : p.Prime) (Q : q.Prime) (ne : p≠q) (sum : p+q=2*n+2) :
    (∃ u v : ℕ, 0<u ∧ 0<v ∧ Nat.Coprime u v ∧ Nat.totient u + Nat.totient v = 2*n) := by
  exact ⟨p,q,P.pos,Q.pos,primes_coprime P Q ne,by rw [Nat.totient_prime P,Nat.totient_prime Q]; have := P.pos; have := Q.pos; omega⟩

lemma lower_three {n q : ℕ} (large : 300 < n) (Q : q.Prime) (sum : 3+q=n+2) : (∃ u v : ℕ, 0<u ∧ 0<v ∧ Nat.Coprime u v ∧ Nat.totient u + Nat.totient v = 2*n) := by
  have c := primes_coprime (by decide : Nat.Prime 3) Q (by omega)
  have b : Nat.Coprime 5 (3*q) := (show Nat.Coprime 5 3 by decide).mul_right
    (primes_coprime (by decide : Nat.Prime 5) Q (by omega))
  refine ⟨5,3*q,by decide,Nat.mul_pos (by decide) Q.pos,b,?_⟩
  rw [Nat.totient_mul c,Nat.totient_prime Q,show Nat.totient 3=2 by decide,show Nat.totient 5=4 by decide]
  omega

lemma lower_distinct {n p q : ℕ} (large : 300 < n) (ev : Even n) (P : p.Prime) (Q : q.Prime)
    (ne : p≠q) (sum : p+q=n+2) : (∃ u v : ℕ, 0<u ∧ 0<v ∧ Nat.Coprime u v ∧ Nat.totient u + Nat.totient v = 2*n) := by
  obtain ⟨t,ht⟩ := ev
  have pbig : 2 < p := by
    have b := P.two_le
    rcases Q.eq_two_or_odd' with h|⟨z,h⟩ <;> omega
  have qbig : 2 < q := by
    have b := Q.two_le
    rcases P.eq_two_or_odd' with h|⟨z,h⟩ <;> omega
  by_cases p3 : p=3
  · subst p; exact lower_three large Q sum
  by_cases q3 : q=3
  · subst q; exact lower_three large P (by omega)
  have c3p := primes_coprime (by decide : Nat.Prime 3) P (Ne.symm p3)
  have c3q := primes_coprime (by decide : Nat.Prime 3) Q (Ne.symm q3)
  have c2p := primes_coprime (by decide : Nat.Prime 2) P (by omega)
  have c2q := primes_coprime (by decide : Nat.Prime 2) Q (by omega)
  have c4p : Nat.Coprime 4 p := c2p.pow_left 2
  have c4q : Nat.Coprime 4 q := c2q.pow_left 2
  have cop : Nat.Coprime (3*p) (4*q) := ((show Nat.Coprime 3 4 by decide).mul_right c3q).mul_left
    (c4p.symm.mul_right (primes_coprime P Q ne))
  refine ⟨3*p,4*q,Nat.mul_pos (by decide) P.pos,Nat.mul_pos (by decide) Q.pos,cop,?_⟩
  rw [Nat.totient_mul c3p,Nat.totient_mul c4q,Nat.totient_prime P,Nat.totient_prime Q,
    show Nat.totient 3=2 by decide,show Nat.totient 4=2 by decide]
  omega

lemma paired_diagonals {n p : ℕ} (large : 300<n) (P : p.Prime) (Q : (n+1).Prime)
    (sum : p+p=n+2) : (∃ u v : ℕ, 0<u ∧ 0<v ∧ Nat.Coprime u v ∧ Nat.totient u + Nat.totient v = 2*n) := by
  have c3 := primes_coprime (by decide : Nat.Prime 3) P (by omega)
  have c := (primes_coprime Q (by decide : Nat.Prime 3) (by omega)).mul_right
    (primes_coprime Q P (by omega))
  refine ⟨n+1,3*p,by omega,Nat.mul_pos (by decide) P.pos,c,?_⟩
  rw [Nat.totient_prime Q,Nat.totient_mul c3,Nat.totient_prime P,show Nat.totient 3=2 by decide]
  omega

/-- Ordinary binary Goldbach, with diagonal representations permitted, implies
the stated coprime-totient representation for every n above the cutoff. -/
theorem of_goldbach_through {n : ℕ} (large : 300<n)
    (gb : ∀ m : ℕ, 2 ≤ m → m ≤ n+1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2*m) :
    (∃ u v : ℕ, 0<u ∧ 0<v ∧ Nat.Coprime u v ∧ Nat.totient u + Nat.totient v = 2*n) := by
  obtain ⟨p,q,P,Q,S⟩ := gb (n+1) (by omega) le_rfl
  by_cases e : p=q
  · subst q
    have pn : p=n+1 := by omega
    have pp : 2 < p := by omega
    have ev : Even n := by
      rcases P.eq_two_or_odd' with h | ⟨z,h⟩
      · omega
      · exact ⟨z,by omega⟩
    obtain ⟨k,hk⟩ := ev
    obtain ⟨a,b,A,B,E⟩ := gb (k+1) (by omega) (by omega)
    by_cases ab : a=b
    · subst b
      exact paired_diagonals large A (pn ▸ P) (by omega)
    · exact lower_distinct large ⟨k,hk⟩ A B ab (by omega)
  · exact upper_pair P Q e (by omega)
/-- For odd n, the even target 2n+2 has a prime pair. Its midpoint is even
and larger than two, so equal summands are automatically impossible. -/
def H1 : Prop :=
  ∀ n : ℕ, 300<n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2*n+2

/-- For even n either scale suffices. Equal summands at the smaller scale
are allowed when the midpoint at the larger scale is also prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 300<n → Even n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p+q=2*n+2) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+2 ∧ (p≠q ∨ (n+1).Prime))

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1.H2 := by
  intro oddcase evencase n large _
  rcases Nat.even_or_odd n with even | odd
  · rcases evencase n large even with ⟨p,q,P,Q,ne,S⟩ | ⟨p,q,P,Q,S,side⟩
    · exact upper_pair P Q ne S
    · by_cases e : p=q
      · subst q
        exact paired_diagonals large P (side.resolve_left (fun no => no rfl)) S
      · exact lower_distinct large even P Q e S
  · obtain ⟨p,q,P,Q,S⟩ := oddcase n large odd
    apply upper_pair P Q _ S
    intro same
    obtain ⟨t,ht⟩ := odd
    rcases P.eq_two_or_odd with h|h <;> omega

end OMA.R_oeis_a306513_R1_H2_R2
