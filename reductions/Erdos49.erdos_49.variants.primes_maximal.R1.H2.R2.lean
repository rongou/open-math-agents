import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

-- Reduction Erdos49.erdos_49.variants.primes_maximal.R1.H2.R2 of step Erdos49.erdos_49.variants.primes_maximal.R1.H2
-- Credit: @jjjojjji

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2

theorem totient_scaled (k n : ℕ) : (k*n).totient ≤ k*n.totient := by
  induction k using Nat.recOnMul generalizing n with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ n
    · simp [Nat.totient_mul_of_prime_of_dvd hp h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul a b ha hb =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact (ha _).trans (Nat.mul_le_mul_left _ (hb n))

theorem distinct_prime_width {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hk : 0 < k) :
    4*(k*(p*q)) ≤ (k*(p*q) - (k*(p*q)).totient + 1)^2 := by
  have h := totient_scaled k (p*q)
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr
    (fun hd => hne (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one))),
    Nat.totient_prime hp, Nat.totient_prime hq] at h
  have hd := Nat.sub_add_cancel (k*(p*q)).totient_le
  have hple := hp.two_le
  have hqle := hq.two_le
  have hdiff : k*p+q ≤ k*(p*q) - (k*(p*q)).totient + 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at h
    zify at hd ⊢
    nlinarith [show (0:ℤ) ≤ ((k:ℤ)-1)*(q-1) by apply mul_nonneg <;> omega]
  calc
    4*(k*(p*q)) ≤ (k*p+q)^2 := by nlinarith [sq_nonneg ((k:ℤ)*p-q)]
    _ ≤ _ := Nat.pow_le_pow_left hdiff 2

theorem prime_power_width {p k : ℕ} (hp : p.Prime) (hn : 28 ≤ p^(k+3)) :
    4*p^(k+3) ≤ (p^(k+3) - (p^(k+3)).totient + 1)^2 := by
  have hlarge : 4 ≤ p^(k+1) := by
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one] at *
      by_contra! small
      have h := Nat.pow_le_pow_left (show p ≤ 3 by omega) 3
      omega
    | succ j =>
      have h := Nat.pow_le_pow_left hp.two_le 2
      have h' : p^2 ≤ p^(j+1+1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
  have hp1 := hp.two_le
  have hfac : p^(k+3) - (p^(k+3)).totient = p^(k+2) := by
    rw [Nat.totient_prime_pow_succ hp (k+2), pow_succ p (k+2)]
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_sub_self (Nat.le_mul_of_pos_right _ hp.pos)]
  rw [hfac]
  calc
    4*p^(k+3) ≤ p^(k+1)*p^(k+3) := Nat.mul_le_mul_right _ hlarge
    _ = (p^(k+2))^2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem unique_square_in_window {x y a b : ℕ}
    (hwidth : (y-x+1)^2 < 4*x) (ha : x < a^2) (hay : a^2 ≤ y)
    (hb : x < b^2) (hby : b^2 ≤ y) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb hby ha hay (by omega)).symm
  by_contra hne
  have hstep : (a+1)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) 2
  have hlen : 2*a ≤ y-x+1 := by nlinarith [Nat.sub_add_cancel (show x ≤ y by omega)]
  have hsq := Nat.pow_le_pow_left hlen 2
  nlinarith

theorem eligible_is_prime_square {x y n : ℕ} (hx : 28 ≤ x) (hx' : x < n)
    (hy : n ≤ y) (hφ : x ≤ n.totient) (hn : ¬n.Prime)
    (hw : (y-x+1)^2 < 4*x) : ∃ p : ℕ, p.Prime ∧ n = p^2 := by
  have hnarrow : (n - n.totient + 1)^2 < 4*n := by
    have := Nat.pow_le_pow_left (show n - n.totient + 1 ≤ y-x+1 by omega) 2
    omega
  by_cases pp : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    rcases k with _ | _ | k
    · simp at hx'; omega
    · simpa using (hn (by simpa using hp)).elim
    rcases k with _ | k
    · exact ⟨p,hp,rfl⟩
    · have := prime_power_width (k:=k) hp (le_trans hx hx'.le)
      exact (hnarrow.not_ge this).elim
  · obtain ⟨p,hp,q,hq,hne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp pp
    have hP := Nat.prime_of_mem_primeFactors hp
    have hQ := Nat.prime_of_mem_primeFactors hq
    obtain ⟨k,hk⟩ := ((Nat.coprime_primes hP hQ).mpr hne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.mul_comm] at hk
    subst n
    have hkpos : 0 < k := by by_contra! h; interval_cases k; simp at hx'
    exact (hnarrow.not_ge (distinct_prime_width hP hQ hne hkpos)).elim

theorem eligible_semiprime {x y n : ℕ} (hx : 1 ≤ x) (hxn : x < n)
    (hny : n ≤ y) (hphi : x ≤ n.totient) (hn : ¬n.Prime)
    (hw : (y-x)^3 < x^2) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, he⟩ := Nat.minFac_dvd n
  change n = p*q at he
  have hq1 : 1 < q := by
    by_contra! hh
    interval_cases q <;> simp_all
  have hpq : p ≤ q := Nat.minFac_le_of_dvd (by omega) (he ▸ dvd_mul_left _ _)
  refine ⟨p,q,hp,?_,hpq,he⟩
  by_contra hq
  have hpq' : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans (he ▸ dvd_mul_left _ _))
  have hp2 : p^2 ≤ q := (Nat.pow_le_pow_left hpq' 2).trans
    (Nat.minFac_sq_le_self (by omega) hq)
  have hh := totient_scaled q p
  rw [Nat.mul_comm q p, ← he, Nat.totient_prime hp] at hh
  have hqw : q ≤ y-x := by
    have hpos := hp.two_le
    rw [he, Nat.mul_comm p q] at hny
    rw [Nat.mul_sub, Nat.mul_one] at hh
    have := Nat.le_mul_of_pos_right q hp.pos
    omega
  have hN : n^2 ≤ q^3 := by
    rw [he, mul_pow, pow_succ' q 2]
    exact Nat.mul_le_mul_right _ hp2
  exact hw.not_ge ((Nat.pow_le_pow_left hxn.le 2).trans (hN.trans (Nat.pow_le_pow_left hqw 3)))

theorem factor_gap {x y p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hxn : x < p*q) (hny : p*q ≤ y) (hphi : x ≤ (p*q).totient) :
    (q-p)^2 + 4*x < (y-x+1)^2 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne),
    Nat.totient_prime hp, Nat.totient_prime hq] at hphi
  have hp' := hp.two_le
  have hq' := hq.two_le
  have hxy : x ≤ y := by omega
  have hsum : p+q ≤ y-x+1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hphi
    zify [hxy] at *
    nlinarith
  have hsq := Nat.pow_le_pow_left hsum 2
  zify [hpq.le,hxy] at *
  nlinarith

-- A prime between the totient of a prime square and the square itself.
def H1 : Prop := ∀ q : ℕ, q.Prime →
  (q^2).totient.primeCounting < (q^2).primeCounting

-- Below the cubic width threshold, only products of two primes can contribute.
def H2 : Prop :=
  ∀ p N : ℕ, 2 < p → p.Prime → p ≤ N →
    (p < 28 ∨ 4*p ≤ (N-p+1)^2) → (N-p)^3 < p^2 →
    ∀ A : Finset ℕ, A ⊆ Finset.Ioc p N →
    (∀ n ∈ A, p ≤ n.totient ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧ n=u*v ∧
      (u<v → (v-u)^2+4*p < (N-p+1)^2)) →
    StrictMonoOn Nat.totient (A : Set ℕ) → p.primeCounting + A.card ≤ N.primeCounting

-- The unrestricted composite-chain bound is needed only on wide intervals.
def H3 : Prop :=
  ∀ p N : ℕ, 2 < p → p.Prime → p ≤ N → p^2 ≤ (N-p)^3 →
    ∀ A : Finset ℕ, A ⊆ Finset.Ioc p N →
    (∀ n ∈ A, ¬n.Prime ∧ p ≤ n.totient) →
    StrictMonoOn Nat.totient (A : Set ℕ) → p.primeCounting + A.card ≤ N.primeCounting

theorem width_reduction (g : H1) (m : H2) (w : H3)
    (p N : ℕ) (hp : 2<p) (hprime : p.Prime) (hle : p ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ioc p N)
    (hc : ∀ n ∈ A, ¬n.Prime ∧ p ≤ n.totient)
    (hmono : StrictMonoOn Nat.totient (A : Set ℕ)) :
    p.primeCounting + A.card ≤ N.primeCounting := by
  by_cases wide : p^2 ≤ (N-p)^3
  · exact w p N hp hprime hle wide A hA hc hmono
  by_cases mid : p < 28 ∨ 4*p ≤ (N-p+1)^2
  · apply m p N hp hprime hle mid (by omega) A hA _ hmono
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (hA hn)
    obtain ⟨hnp,ht⟩ := hc n hn
    obtain ⟨u,v,hpu,hpv,hov,he⟩ := eligible_semiprime (by omega) hl hu ht hnp (by omega)
    refine ⟨ht,u,v,hpu,hpv,hov,he,?_⟩
    subst n
    exact fun h => factor_gap hpu hpv h hl hu ht
  by_cases hne : A.Nonempty
  · obtain ⟨n,hn⟩ := hne
    have sq (z : ℕ) (hz : z ∈ A) : ∃ q : ℕ, q.Prime ∧ z=q^2 := by
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (hA hz)
      exact eligible_is_prime_square (by omega) hl hu (hc z hz).2 (hc z hz).1 (by omega)
    obtain ⟨q,hq,hq2⟩ := sq n hn
    have hone : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨a,_,ha⟩ := sq i hi
      obtain ⟨b,_,hb⟩ := sq j hj
      obtain ⟨hil,hiu⟩ := Finset.mem_Ioc.mp (hA hi)
      obtain ⟨hjl,hju⟩ := Finset.mem_Ioc.mp (hA hj)
      subst i; subst j
      rw [unique_square_in_window (by omega : (N-p+1)^2 < 4*p) hil hiu hjl hju]
    have hlt := (Nat.monotone_primeCounting (hc n hn).2).trans_lt (hq2 ▸ g q hq : n.totient.primeCounting < n.primeCounting)
    have hup := Nat.monotone_primeCounting (Finset.mem_Ioc.mp (hA hn)).2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.add_zero]
    exact Nat.monotone_primeCounting hle

theorem main : H1 → H2 → H3 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1.H2 := width_reduction

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2