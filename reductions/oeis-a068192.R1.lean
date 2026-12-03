import OMAStatements.S_oeis_a068192

-- Reduction oeis-a068192.R1 of A068192: Let a(1)=2, f(n) = 4*a(1)*a(2)*...*a(n-1) for n >= 1 and a(n) = f(n)-prevprime(f(n)-1) for n >= 2, where prevprime(x) is the large
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a068192_R1

open OMA.S_oeis_a068192

private lemma prevPrime_bdd (x : ℕ) : BddAbove {p : ℕ | p < x ∧ Nat.Prime p} := by
  refine ⟨x, ?_⟩
  intro p hp
  exact (show p < x from hp.1).le

private lemma prevPrime_bounds {x : ℕ} (hx : 3 ≤ x) :
    prevPrime x < x ∧ (prevPrime x).Prime := by
  have hne : {p : ℕ | p < x ∧ Nat.Prime p}.Nonempty :=
    ⟨2, by omega, Nat.prime_two⟩
  exact Nat.sSup_mem hne (prevPrime_bdd x)

private lemma le_prevPrime {x p : ℕ} (hpx : p < x) (hp : p.Prime) : p ≤ prevPrime x :=
  le_csSup (prevPrime_bdd x) ⟨hpx, hp⟩

private lemma primeOfShortGap (P b : ℕ) (hP : 2 ≤ P)
    (hcover : ∀ r ≤ b, r.Prime → r ∣ 4 * P)
    (hshort : ∃ p : ℕ, p.Prime ∧ p < 4 * P - 1 ∧ 4 * P - p < (b+1)^2) :
    (4 * P - prevPrime (4 * P - 1)).Prime := by
  let q := prevPrime (4 * P - 1)
  have ⟨hqx, hqp⟩ := prevPrime_bounds (x := 4 * P - 1) (by omega)
  obtain ⟨p, hpp, hpl, hclose⟩ := hshort
  have hpq : p ≤ q := le_prevPrime hpl hpp
  have hgap : 4 * P - q < (b + 1)^2 :=
    (Nat.sub_le_sub_left hpq _).trans_lt hclose
  obtain ⟨s, hsp, hsl, hsu⟩ := Nat.bertrand (2 * P - 1) (by omega)
  have hsq : s ≤ q := le_prevPrime (by omega) hsp
  have hlarge : 2 * P ≤ q := by omega
  have hqnot : ¬ q ∣ 4 * P := by
    intro hd
    rcases hqp.dvd_mul.mp hd with h4 | hprod
    · have h2 : q ∣ 2 := hqp.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h4)
      have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < P) hprod
      omega
  by_contra hcomp
  let r := (4 * P - q).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ 4 * P - q := Nat.minFac_dvd _
  have hrsq : r^2 ≤ 4 * P - q := Nat.minFac_sq_le_self (by omega) hcomp
  have hrl : r ≤ b := by
    by_contra! hlt
    have hpow := Nat.pow_le_pow_left (by omega : b + 1 ≤ r) 2
    omega
  have hrf := hcover r hrl hr
  have hrq : r ∣ q := by
    have hd := Nat.dvd_sub hrf hrd
    rwa [Nat.sub_sub_self (by omega : q ≤ 4 * P)] at hd
  have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
  rw [he] at hrf
  exact hqnot hrf

/-- The finite initial segment listed by Fiorentini. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 1000 → (aSeq n).Prime

/-- When all terms are prime so far, the running product covers the primes
through twice the integer fourth root of n cubed. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → (∀ j < n, (aSeq j).Prime) →
    ∀ p ≤ 2 * Nat.sqrt (Nat.sqrt (n ^ 3)), p.Prime →
      p ∣ 4 * ∏ j : Fin n, aSeq j.1

/-- Below the running product there is a prime at distance less than
the square of one plus the coverage threshold. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → (∀ j < n, (aSeq j).Prime) →
    ∃ p : ℕ, p.Prime ∧ p < 4 * (∏ j : Fin n, aSeq j.1) - 1 ∧
      4 * (∏ j : Fin n, aSeq j.1) - p < (2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a068192.main := by
  intro hbase hcover hshort n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1000
    · exact hbase n hn
    have hlarge : 1000 ≤ n := le_of_not_gt hn
    let P := ∏ j : Fin n, aSeq j.1
    have hPpos : 0 < P := Finset.prod_pos fun j _ => (ih j.1 j.2).pos
    have hdvd : 2 ∣ P := by
      let j : Fin n := ⟨0, by omega⟩
      have hd := Finset.dvd_prod_of_mem (fun j : Fin n => aSeq j.1) (Finset.mem_univ j)
      simpa only [j, aSeq] using hd
    have hP : 2 ≤ P := Nat.le_of_dvd hPpos hdvd
    have hprime := primeOfShortGap P (2 * Nat.sqrt (Nat.sqrt (n ^ 3))) hP
      (hcover n hlarge ih) (hshort n hlarge ih)
    cases n with
    | zero => omega
    | succ m =>
      rw [aSeq]
      exact hprime

end OMA.R_oeis_a068192_R1
