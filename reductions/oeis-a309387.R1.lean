import OMAStatements.S_oeis_a309387
import Mathlib

/-!
By index 2d the greedy sequence has used d. Hence the only obstruction at
an odd prime q other than p is a previously unused p*e in the narrow interval
(q/2,q), with e dividing (q-1)/2. In particular all safe primes are fixed
regardless of size. For p congruent to one modulo four the value 2p has
appeared by index p, extending the fixed-prime interval to q<3p.
-/

namespace OMA.R_oeis_a309387_R1

open OMA.S_oeis_a309387

private theorem choose_min {p n v : ℕ} {u : Finset ℕ} (pos : 0<v) (dvd : v ∣ p*n.choose 2)
    (absent : v ∉ u) (minimal : ∀ d, 0<d → d ∣ p*n.choose 2 → d ∉ u → v≤d) :
    leastUnusedDivisor p n u = v := by
  let S := {d : ℕ | 0<d ∧ d ∣ p*n.choose 2 ∧ d ∉ u}
  have hv : v ∈ S := ⟨pos,dvd,absent⟩
  have h := Nat.sInf_mem (show S.Nonempty from ⟨v,hv⟩)
  exact le_antisymm (Nat.sInf_le hv) (minimal _ h.1 h.2.1 h.2.2)

private theorem pick_divides {p n : ℕ} {u : Finset ℕ} {q : ℕ}
    (eq : leastUnusedDivisor p n u=q) (hq : 0<q) : q ∣ p*n.choose 2 := by
  let S := {d : ℕ | 0<d ∧ d ∣ p*n.choose 2 ∧ d ∉ u}
  change sInf S=q at eq
  rcases Set.eq_empty_or_nonempty S with he | hn
  · simp [he] at eq
    omega
  · have h := Nat.sInf_mem hn
    rw [eq] at h
    exact h.2.1

private theorem prefix_mono (p : ℕ) : Monotone (usedPrefix p) :=
  monotone_nat_of_le_succ fun n => Finset.subset_insert _ _

private theorem inserted {p n v : ℕ} (hn : 0<n) (eq : a p n=v) : v ∈ usedPrefix p n := by
  cases n with
  | zero => omega
  | succ n => simpa only [← eq, a, Nat.add_one_sub_one, usedPrefix] using
      (Finset.mem_insert_self (leastUnusedDivisor p (n+1) (usedPrefix p n)) (usedPrefix p n))

private theorem first (p : ℕ) : usedPrefix p 1 = {1} := by
  have h : leastUnusedDivisor p 1 ∅=1 := choose_min (by decide) (one_dvd _) (by simp)
    (fun _ pos _ _ => pos)
  simp [usedPrefix,h]

private theorem multiplier_seen {p q : ℕ} (hp : p.Prime) (hq : 2≤q) : p ∈ usedPrefix p q := by
  apply prefix_mono p hq
  apply inserted (by decide : 0<2)
  change leastUnusedDivisor p 2 (usedPrefix p 1)=p
  rw [first]
  apply choose_min hp.pos (by simp) (by simpa using hp.ne_one)
  intro d _ hd hn
  have dp : d ∣ p := by simpa using hd
  rcases (Nat.dvd_prime hp).mp dp with rfl | rfl
  · simp at hn
  · exact le_rfl

/-- Every positive integer has been selected by twice its own index. -/
theorem half_covered (p : ℕ) : ∀ d : ℕ, 0<d → d ∈ usedPrefix p (2*d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro pos
    by_cases seen : d ∈ usedPrefix p (2*d-1)
    · exact prefix_mono p (Nat.sub_le _ _) seen
    apply inserted (by omega : 0<2*d)
    change leastUnusedDivisor p (2*d) (usedPrefix p (2*d-1)) = d
    have tri : (2*d).choose 2 = d*(2*d-1) := by
      rw [Nat.choose_two_right,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    apply choose_min pos (by rw [tri]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _) seen
    intro e he _ unused
    by_contra! smaller
    exact unused (prefix_mono p (by omega : 2*e≤2*d-1) (ih e smaller he))

private theorem fresh_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : q≠p) :
    ∀ n : ℕ, n<q → q ∉ usedPrefix p n := by
  intro n
  induction n with
  | zero => simp [usedPrefix]
  | succ n ih =>
    intro hlt
    by_cases zero : n=0
    · subst n
      simpa [first] using hq.ne_one
    rw [usedPrefix,Finset.mem_insert]
    rintro (eq | old)
    · have div := pick_divides eq.symm hq.pos
      rcases hq.dvd_mul.mp div with qp | qt
      · exact ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp qp)
      · have v : q ∣ (n+1)*n := by
          have form := Nat.add_one_mul_choose_eq n 1
          simp only [Nat.choose_one_right] at form
          rw [form]
          exact dvd_mul_of_dvd_left qt _
        rcases hq.dvd_mul.mp v with left | right
        · have := Nat.le_of_dvd (Nat.succ_pos _) left
          omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero zero) right
          omega
    · exact ih (by omega) old

private theorem odd_triangle {q : ℕ} (hq : Odd q) :
    q.choose 2=q*((q-1)/2) := by
  rw [Nat.choose_two_right,Nat.mul_div_assoc]
  obtain ⟨k,hk⟩ := hq
  exact ⟨k,by omega⟩

/-- Exact obstruction at a prime index: only small multiples of the
multiplier in the upper half of the interval need to be tested. -/
theorem prime_criterion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (oq : q≠2) (ne : q≠p) :
    a p q=q ↔ ∀ e : ℕ, e ∣ (q-1)/2 → q<2*(p*e) → p*e<q → p*e ∈ usedPrefix p (q-1) := by
  let h := (q-1)/2
  have hq3 : 3≤q := by have := hq.two_le; omega
  have qform : q=2*h+1 := by obtain ⟨k,hk⟩ := hq.odd_of_ne_two oq; dsimp [h]; omega
  have ht : q.choose 2=q*h := odd_triangle (hq.odd_of_ne_two oq)
  have factor : p*q.choose 2=q*(p*h) := by rw [ht]; ring
  have fresh := fresh_prime hp hq ne (q-1) (by omega)
  constructor
  · intro eq e he high low
    by_contra absent
    have em : p*e ∣ p*q.choose 2 := by
      rw [factor]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left p he) _
    have poss : p*e ∈ {d : ℕ | 0<d ∧ d ∣ p*q.choose 2 ∧ d ∉ usedPrefix p (q-1)} :=
      ⟨by omega,em,absent⟩
    have cmp : a p q ≤ p*e := Nat.sInf_le poss
    omega
  · intro test
    apply choose_min hq.pos (by rw [factor]; exact dvd_mul_right _ _) fresh
    intro d pos dd new
    by_contra! below
    have cop : q.Coprime d := hq.coprime_iff_not_dvd.mpr
      (fun qd => (Nat.not_le_of_lt below) (Nat.le_of_dvd pos qd))
    rw [factor] at dd
    have dh := cop.symm.dvd_of_dvd_mul_left dd
    by_cases little : 2*d ≤ q-1
    · exact new (prefix_mono p little (half_covered p d pos))
    by_cases pd : p ∣ d
    · obtain ⟨e,rfl⟩ := pd
      apply new (test e (Nat.dvd_of_mul_dvd_mul_left hp.pos dh) (by omega) below)
    · have divisor := (hp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left dh
      have := Nat.le_of_dvd (by omega : 0<h) divisor
      omega

/-- Every safe prime distinct from the multiplier is fixed. -/
theorem safe_prime_fixed {p q : ℕ} (hp : p.Prime) (op : p≠2) (hq : q.Prime)
    (ne : q≠p) (safe : ((q-1)/2).Prime) : a p q=q := by
  have h2 := safe.two_le
  have hp2 := hp.two_le
  have hq2 : q≠2 := by omega
  apply (prime_criterion hp hq hq2 ne).mpr
  intro e he _ low
  rcases (Nat.dvd_prime safe).mp he with rfl | rfl
  · simpa using (multiplier_seen hp (by omega : 2≤q-1))
  · have lower := Nat.mul_le_mul_right ((q-1)/2) (by omega : 3≤p)
    omega

/-- When p=1 mod 4, 2p is present by step p. -/
theorem double_seen {p : ℕ} (hp : p.Prime) (residue : p%4=1) :
    2*p ∈ usedPrefix p p := by
  have hp2 := hp.two_le
  have hp5 : 5≤p := by omega
  by_cases old : 2*p ∈ usedPrefix p (p-1)
  · exact prefix_mono p (Nat.sub_le _ _) old
  apply inserted hp.pos
  let h := (p-1)/2
  have hs : h=2*(p/4) := by dsimp [h]; omega
  have ht : p.choose 2=p*h := odd_triangle (hp.odd_of_ne_two (by omega))
  apply choose_min (by omega)
  · rw [ht,hs]
    exact ⟨p*(p/4),by ring⟩
  · exact old
  · intro d pos hd unused
    by_contra! low
    rw [ht] at hd
    by_cases pd : p ∣ d
    · obtain ⟨e,rfl⟩ := pd
      have below : e<2 := by by_contra! v; nlinarith [Nat.mul_le_mul_left p v]
      have nonzero : e≠0 := by rintro rfl; simp at pos
      have : e=1 := by omega
      subst e
      exact unused (by simpa using (multiplier_seen hp (by omega : 2≤p-1)))
    · have cop := (hp.coprime_iff_not_dvd.mpr pd).symm
      have div := cop.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_left hd)
      have small := Nat.le_of_dvd (by dsimp [h]; omega : 0<h) div
      exact unused (prefix_mono p (by dsimp [h] at small; omega : 2*d≤p-1) (half_covered p d pos))

private theorem short_fixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (oq : q≠2)
    (ne : q≠p) (small : q<2*p ∨ p%4=1 ∧ q<3*p) : a p q=q := by
  have hp0 := hp.pos
  have hq2 := hq.two_le
  apply (prime_criterion hp hq oq ne).mpr
  intro e _ high low
  have nz : e≠0 := by rintro rfl; simp at high
  have h0 : 0<e := Nat.pos_of_ne_zero nz
  rcases small with h | ⟨res,h⟩
  · have lt : e<2 := by by_contra! v; nlinarith [Nat.mul_le_mul_left p v]
    have : e=1 := by omega
    simpa [this] using (multiplier_seen hp (by omega : 2≤q-1))
  · have lt : e<3 := by by_contra! v; nlinarith [Nat.mul_le_mul_left p v]
    interval_cases e
    · simpa using (multiplier_seen hp (by omega : 2≤q-1))
    · exact (by simpa [Nat.mul_comm] using
        (prefix_mono p (by omega : p≤q-1) (double_seen hp res)))

def H1 : Prop := ∃ P : ℕ, ∀ p q : ℕ, P≤p → p.Prime → q.Prime → p%4=1 → 3*p≤q →
  ¬ ((q-1)/2).Prime → ∀ e : ℕ, e ∣ (q-1)/2 → q<2*(p*e) → p*e<q →
  p*e ∈ usedPrefix p (q-1)

def H2 : Prop := ∃ P : ℕ, ∀ p q : ℕ, P≤p → p.Prime → q.Prime → p%4=3 → 2*p≤q →
  ¬ ((q-1)/2).Prime → ∀ e : ℕ, e ∣ (q-1)/2 → q<2*(p*e) → p*e<q →
  p*e ∈ usedPrefix p (q-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309387.main := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro p hp pprime op q qprime oq ne
  by_cases safe : ((q-1)/2).Prime
  · exact safe_prime_fixed pprime op qprime ne safe
  by_cases small : q<2*p ∨ p%4=1 ∧ q<3*p
  · exact short_fixed pprime qprime oq ne small
  apply (prime_criterion pprime qprime oq ne).mpr
  obtain ⟨k,hk⟩ := pprime.odd_of_ne_two op
  by_cases h1 : p%4=1
  · exact hA p q ((le_max_left _ _).trans hp) pprime qprime h1 (by omega) safe
  · exact hB p q ((le_max_right _ _).trans hp) pprime qprime (by omega) (by omega) safe

end OMA.R_oeis_a309387_R1
