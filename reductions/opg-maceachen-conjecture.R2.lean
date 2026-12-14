import OMAStatements.S_opg_maceachen_conjecture
import Mathlib.Tactic.Push

/-!
Let m be a product of distinct primorials. If q is one of its prime labels,
then every prime up to q divides m. For a prime p > q these factors cannot
divide the positive distance d between p and m. Only primes in (q, √d]
can therefore witness compositeness. In particular, shifts sufficiently
close to p, on either side, pass the test without any trial divisions.

H1 is the local sieve criterion for arbitrary multiples of a primorial.
H2 is a one-sided covering problem. It concerns only primes p for which
every lower candidate has a residual divisor and every upper candidate has
a nonempty residual trial interval. For such a p it asks for a surviving
upper shift. Lower surviving shifts and empty upper trial intervals are
already taken care of by the reduction.
-/

namespace OMA.R_opg_maceachen_conjecture_R2

def H1 : Prop :=
  ∀ p m q : ℕ, p.Prime → q < p → primorial q ∣ m → 0 < Nat.dist p m →
    (∀ r : ℕ, r.Prime → q < r → r ^ 2 ≤ Nat.dist p m → ¬ r ∣ Nat.dist p m) →
    Nat.dist p m = 1 ∨ (Nat.dist p m).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    (∀ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) → ∀ q ∈ S, q < p →
      p ≠ S.prod primorial → S.prod primorial < 2 * p →
      ∃ r : ℕ, r.Prime ∧ q < r ∧ r ^ 2 ≤ Nat.dist p (S.prod primorial) ∧
        (S.prod primorial < p → r ∣ Nat.dist p (S.prod primorial))) →
    ∃ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) ∧ ∃ q ∈ S, q < p ∧
      p < S.prod primorial ∧ S.prod primorial < 2 * p ∧
      ∀ r : ℕ, r.Prime → q < r → r ^ 2 ≤ S.prod primorial - p →
        ¬ r ∣ S.prod primorial - p

theorem main : H1 → H2 → type_of% @OMA.S_opg_maceachen_conjecture.main := by
  classical
  intro hsieve hcover p hp hodd
  by_contra hnone
  have obstruct (S : Finset ℕ) (hS : ∀ k ∈ S, Nat.Prime k) (q : ℕ) (hq : q ∈ S)
      (hqp : q < p) (hne : p ≠ S.prod primorial) (hbound : S.prod primorial < 2 * p) :
      ∃ r : ℕ, r.Prime ∧ q < r ∧ r ^ 2 ≤ Nat.dist p (S.prod primorial) ∧
        r ∣ Nat.dist p (S.prod primorial) := by
    by_contra h
    push Not at h
    have result := hsieve p (S.prod primorial) q hp hqp
      (Finset.dvd_prod_of_mem primorial hq) (Nat.dist_pos_of_ne hne) h
    have hpos : 0 < S.prod primorial := Finset.prod_pos fun k _ => primorial_pos k
    have hlt : Nat.dist p (S.prod primorial) < p := by unfold Nat.dist; omega
    apply hnone
    refine ⟨S, hS, ?_⟩
    exact result.imp_right fun hprime => ⟨hprime, hlt⟩
  obtain ⟨S, hS, q, hq, hqp, hupper, hbound, hfree⟩ := hcover p hp hodd (by
    intro S hS q hq hqp hne hbound
    obtain ⟨r, hr, hqr, hs, hd⟩ := obstruct S hS q hq hqp hne hbound
    exact ⟨r, hr, hqr, hs, fun _ => hd⟩)
  obtain ⟨r, hr, hqr, hs, hd⟩ := obstruct S hS q hq hqp hupper.ne hbound
  rw [Nat.dist_eq_sub_of_le hupper.le] at hs hd
  exact hfree r hr hqr hs hd

end OMA.R_opg_maceachen_conjecture_R2
