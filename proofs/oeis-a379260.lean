import OMAStatements.S_oeis_a379260
import Mathlib

namespace OMA.Aux176b
open OMA.S_oeis_a379260

def pinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

def pk_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite pinf k

def pk_lt {a b : ℕ} : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b ↔ a < b :=
  (Nat.nth_strictMono pinf).lt_iff_lt

def next_le (k q : ℕ) (hq : q.Prime) (h : Nat.nth Nat.Prime k < q) :
    Nat.nth Nat.Prime (k + 1) ≤ q := by
  rw [← Nat.nth_count hq] at h ⊢
  have := pk_lt.mp h
  exact (Nat.nth_strictMono pinf).monotone (by omega)

def bt_zero (k : ℕ) : bt k 0 = (1, 1) := by rw [bt]; simp

def bt_three (k j : ℕ) (hj : j ≠ 0) : bt k (3 * j) = bt (k + 1) j := by
  rw [bt]; simp [hj]

def bt_one (k j : ℕ) : bt k (3 * j + 1) =
    (Nat.nth Nat.Prime k * (bt (k + 1) j).1, (bt (k + 1) j).2) := by
  rw [bt]
  have h1 : (3 * j + 1) / 3 = j := by omega
  simp [h1, show (3 * j + 1) % 3 = 1 by omega]

def bt_two (k j : ℕ) : bt k (3 * j + 2) =
    ((bt (k + 1) (j + 1)).1, Nat.nth Nat.Prime k * (bt (k + 1) (j + 1)).2) := by
  rw [bt]
  have h1 : (3 * j + 2) / 3 = j := by omega
  simp [h1, show (3 * j + 2) % 3 = 2 by omega]

def G (P N : ℕ) : Prop := N = 1 ∨ ∃ q, q.Prime ∧ q ∣ P ∧ ∀ r, r.Prime → r ∣ N → r < q

def enc (n : ℕ) : ∀ k P N, Squarefree P → Squarefree N → Nat.Coprime P N →
    (∀ q, q.Prime → q ∣ P * N → Nat.nth Nat.Prime k ≤ q ∧ q < Nat.nth Nat.Prime (k + n)) →
    G P N → ∃ i, bt k i = (P, N) := by
  induction n with
  | zero =>
    intro k P N _ _ _ hr _
    have hPN : P * N = 1 := by
      by_contra h
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h
      have := hr q hq hqd
      simp only [Nat.add_zero] at this
      omega
    refine ⟨0, ?_⟩
    rw [bt_zero, (mul_eq_one.mp hPN).1, (mul_eq_one.mp hPN).2]
  | succ n ih =>
    intro k P N hP hN hc hr hG
    set q0 := Nat.nth Nat.Prime k with hq0
    have hq0p : q0.Prime := pk_prime k
    -- primes dividing P*N other than q0 are at least the next prime
    have hrange : ∀ q, q.Prime → q ∣ P * N → q ≠ q0 →
        Nat.nth Nat.Prime (k + 1) ≤ q ∧ q < Nat.nth Nat.Prime (k + 1 + n) := by
      intro q hq hd hne
      have := hr q hq hd
      refine ⟨next_le k q hq (lt_of_le_of_ne this.1 (Ne.symm hne)), ?_⟩
      rw [show k + 1 + n = k + (n + 1) by omega]; exact this.2
    by_cases hdP : q0 ∣ P
    · obtain ⟨P', rfl⟩ := hdP
      have hP' : Squarefree P' := hP.of_mul_right
      have hnot : ¬ q0 ∣ P' := by
        intro h
        obtain ⟨c, rfl⟩ := h
        have := hP q0 ⟨c, by ring⟩
        exact hq0p.one_lt.ne' (Nat.isUnit_iff.mp this)
      have hnotN : ¬ q0 ∣ N :=
        (Nat.Prime.coprime_iff_not_dvd hq0p).mp (Nat.Coprime.coprime_dvd_left (dvd_mul_right q0 P') hc)
      obtain ⟨i', hi'⟩ := ih (k + 1) P' N hP' hN (Nat.Coprime.coprime_dvd_left (dvd_mul_left P' q0) hc)
        (by
          intro q hq hd
          apply hrange q hq (hd.trans (mul_dvd_mul_right (dvd_mul_left P' q0) N))
          intro hqe; subst hqe
          rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
          · exact hnot h
          · exact hnotN h)
        (by
          rcases hG with h | ⟨q, hq, hqP, hqr⟩
          · exact Or.inl h
          · by_cases hN1 : N = 1
            · exact Or.inl hN1
            right
            refine ⟨q, hq, ?_, hqr⟩
            obtain ⟨r, hr', hrd⟩ := Nat.exists_prime_and_dvd hN1
            have h1 := hqr r hr' hrd
            have h2 := (hr r hr' (dvd_mul_of_dvd_right hrd _)).1
            rcases (Nat.Prime.dvd_mul hq).mp hqP with h | h
            · exfalso
              have := (Nat.prime_dvd_prime_iff_eq hq hq0p).mp h
              omega
            · exact h)
      exact ⟨3 * i' + 1, by rw [bt_one, hi']⟩
    by_cases hdN : q0 ∣ N
    · obtain ⟨N', rfl⟩ := hdN
      have hN' : Squarefree N' := hN.of_mul_right
      have hnot : ¬ q0 ∣ N' := by
        intro h
        obtain ⟨c, rfl⟩ := h
        have := hN q0 ⟨c, by ring⟩
        exact hq0p.one_lt.ne' (Nat.isUnit_iff.mp this)
      have hGq : ∃ q, q.Prime ∧ q ∣ P ∧ ∀ r, r.Prime → r ∣ q0 * N' → r < q := by
        rcases hG with h | h
        · exfalso; exact hq0p.one_lt.ne' (mul_eq_one.mp h).1
        · exact h
      obtain ⟨q, hq, hqP, hqr⟩ := hGq
      obtain ⟨i', hi'⟩ := ih (k + 1) P N' hP hN' (Nat.Coprime.coprime_dvd_right (dvd_mul_left N' q0) hc)
        (by
          intro r hr' hd
          apply hrange r hr' (hd.trans (mul_dvd_mul_left P (dvd_mul_left N' q0)))
          intro hqe; subst hqe
          rcases (Nat.Prime.dvd_mul hr').mp hd with h | h
          · exact hdP h
          · exact hnot h)
        (Or.inr ⟨q, hq, hqP, fun r hr' hd => hqr r hr' (hd.trans (dvd_mul_left N' q0))⟩)
      have hi0 : i' ≠ 0 := by
        rintro rfl
        rw [bt_zero] at hi'
        have : P = 1 := (Prod.mk.inj hi').1.symm
        subst this
        exact hq.one_lt.ne' (Nat.dvd_one.mp hqP)
      refine ⟨3 * (i' - 1) + 2, ?_⟩
      rw [bt_two, show i' - 1 + 1 = i' by omega, hi']
    · obtain ⟨i', hi'⟩ := ih (k + 1) P N hP hN hc
        (by
          intro r hr' hd
          apply hrange r hr' hd
          intro hqe; subst hqe
          rcases (Nat.Prime.dvd_mul hr').mp hd with h | h
          · exact hdP h
          · exact hdN h)
        hG
      by_cases hi0 : i' = 0
      · subst hi0
        exact ⟨0, by rw [bt_zero] at hi' ⊢; exact hi'⟩
      · exact ⟨3 * i', by rw [bt_three k i' hi0, hi']⟩

def of_pair (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) (hc : Nat.Coprime a b) :
    ∃ i, A379049 i = a + b := by
  have hbound : ∀ q, q.Prime → q ∣ a * b → Nat.nth Nat.Prime 0 ≤ q ∧ q < Nat.nth Nat.Prime (0 + (a * b + 1)) := by
    intro q hq hd
    refine ⟨by rw [Nat.nth_prime_zero_eq_two]; exact hq.two_le, ?_⟩
    have h1 : q ≤ a * b := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero)) hd
    have h2 := (Nat.nth_strictMono pinf).id_le (0 + (a * b + 1))
    simp only [id] at h2
    omega
  by_cases h1 : a * b = 1
  · obtain ⟨i, hi⟩ := enc (a * b + 1) 0 a b ha hb hc hbound (Or.inl (mul_eq_one.mp h1).2)
    exact ⟨i, by simp [A379049, hi]⟩
  · obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image (a * b).primeFactors id
      (Nat.nonempty_primeFactors.mpr (by
        have := mul_ne_zero ha.ne_zero hb.ne_zero; omega))
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ a * b := Nat.dvd_of_mem_primeFactors hq
    have hmax : ∀ r, r.Prime → r ∣ a * b → r ≤ q := fun r hr hrd =>
      hqmax r (Nat.mem_primeFactors.mpr ⟨hr, hrd, mul_ne_zero ha.ne_zero hb.ne_zero⟩)
    rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
    · have hG : G a b := Or.inr ⟨q, hqp, h, fun r hr hrd => by
        have := hmax r hr (dvd_mul_of_dvd_right hrd a)
        rcases this.lt_or_eq with h' | h'
        · exact h'
        · subst h'
          exact absurd (Nat.dvd_one.mp (by
            have := Nat.dvd_gcd h hrd; rw [hc] at this; exact this)) hr.one_lt.ne'⟩
      obtain ⟨i, hi⟩ := enc (a * b + 1) 0 a b ha hb hc hbound hG
      exact ⟨i, by simp [A379049, hi]⟩
    · have hG : G b a := Or.inr ⟨q, hqp, h, fun r hr hrd => by
        have := hmax r hr (dvd_mul_of_dvd_left hrd b)
        rcases this.lt_or_eq with h' | h'
        · exact h'
        · subst h'
          exact absurd (Nat.dvd_one.mp (by
            have := Nat.dvd_gcd hrd h; rw [hc] at this; exact this)) hr.one_lt.ne'⟩
      obtain ⟨i, hi⟩ := enc (a * b + 1) 0 b a hb ha hc.symm (by
        intro q hq hd; exact hbound q hq (by rwa [mul_comm])) hG
      exact ⟨i, by simp [A379049, hi, add_comm]⟩

/-- The remaining analytic input: every m ≥ 2 is a sum of two coprime squarefree numbers. -/
def Sum2 : Prop := ∀ m : ℕ, 2 ≤ m → ∃ a b : ℕ, a + b = m ∧ Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b

def reduction (h : Sum2) : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, A379049 i = m := by
  intro m hm
  obtain ⟨a, b, rfl, ha, hb, hc⟩ := h m hm
  exact of_pair a b ha hb hc

end OMA.Aux176b

namespace OMA.Aux177s

def Phi (x m : ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n m)).card

def Psi (x : ℕ) (S : Finset ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun n => ∀ q ∈ S, ¬ q ∣ n)).card

def Psi_insert (x q : ℕ) (S : Finset ℕ) (hq : q.Prime) (hqS : q ∉ S)
    (hS : ∀ p ∈ S, p.Prime) :
    Psi x (insert q S) + Psi (x / q) S = Psi x S := by
  unfold Psi
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 x).filter (fun n => ∀ q ∈ S, ¬ q ∣ n)) (fun n => ¬ q ∣ n)
  rw [← hsplit]
  congr 1
  · congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
    tauto
  · rw [Finset.filter_filter]
    symm
    refine Finset.card_bij (fun n _ => n / q) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, not_not] at hn ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
      obtain ⟨k, rfl⟩ := h4
      have hq0 : 0 < q := hq.pos
      rw [Nat.mul_div_cancel_left _ hq0]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hq0).mpr (by linarith [mul_comm q k])
      · intro p hp hpk
        exact h3 p hp (dvd_mul_of_dvd_right hpk q)
    · intro a ha b hb hab
      simp only [Finset.mem_filter, not_not] at ha hb
      obtain ⟨k, rfl⟩ := ha.2.2
      obtain ⟨l, rfl⟩ := hb.2.2
      have hq0 : 0 < q := hq.pos
      rw [Nat.mul_div_cancel_left _ hq0, Nat.mul_div_cancel_left _ hq0] at hab
      rw [hab]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      have hq0 : 0 < q := hq.pos
      refine ⟨q * k, ?_, by rw [Nat.mul_div_cancel_left _ hq0]⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, not_not]
      refine ⟨⟨?_, ?_⟩, ?_, dvd_mul_right q k⟩
      · exact Nat.mul_pos hq0 h1
      · have := (Nat.le_div_iff_mul_le hq0).mp h2; linarith [mul_comm q k]
      · intro p hp hpd
        have hpp := hS p hp
        rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
        · have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
          exact hqS (this ▸ hp)
        · exact h3 p hp h

def uB (k : ℕ) : ℚ := if k = 0 then 0 else 2 ^ (k - 1)
def lB (k : ℕ) : ℚ := if k = 0 then 0 else 2 ^ (k - 1) - 1

def uB_succ (k : ℕ) : uB (k + 1) = uB k + lB k + 1 := by
  unfold uB lB
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

def lB_succ (k : ℕ) : lB (k + 1) = lB k + uB k := by
  unfold uB lB
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

def Pr (S : Finset ℕ) : ℚ := ∏ q ∈ S, (1 - (q : ℚ)⁻¹)

def Pr_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 ≤ Pr S := by
  unfold Pr
  apply Finset.prod_nonneg
  intro q hq
  have : (1 : ℚ) ≤ q := by exact_mod_cast (hS q hq).one_lt.le
  have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
  linarith

def Pr_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Pr S ≤ 1 := by
  unfold Pr
  apply Finset.prod_le_one
  · intro q hq
    have : (1 : ℚ) ≤ q := by exact_mod_cast (hS q hq).one_lt.le
    have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  · intro q hq
    have : (0 : ℚ) < q := by exact_mod_cast (hS q hq).pos
    have : 0 < (q : ℚ)⁻¹ := inv_pos.mpr this
    linarith

def Psi_bounds (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∀ x : ℕ,
    (Psi x S : ℚ) ≤ x * Pr S + uB S.card ∧ (x : ℚ) * Pr S ≤ Psi x S + lB S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have : Psi x ∅ = x := by simp [Psi]
    simp [this, Pr, uB, lB]
  | insert q S hqS ih =>
    intro x
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hrec := Psi_insert x q S hq hqS hS'
    have hrecQ : (Psi x (insert q S) : ℚ) = Psi x S - Psi (x / q) S := by
      rw [← hrec]; push_cast; ring
    obtain ⟨u1, l1⟩ := ih hS' x
    obtain ⟨u2, l2⟩ := ih hS' (x / q)
    have hP0 := Pr_nonneg S hS'
    have hP1 := Pr_le_one S hS'
    have hPi : Pr (insert q S) = (1 - (q : ℚ)⁻¹) * Pr S := by
      unfold Pr; rw [Finset.prod_insert hqS]
    rw [Finset.card_insert_of_notMem hqS, uB_succ, lB_succ, hrecQ, hPi]
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
    -- floor facts
    have hfl1 : ((x / q : ℕ) : ℚ) ≤ (x : ℚ) * (q : ℚ)⁻¹ := by
      rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    have hfl2 : (x : ℚ) * (q : ℚ)⁻¹ - 1 ≤ ((x / q : ℕ) : ℚ) := by
      have h := Nat.div_add_mod x q
      have hm : x % q < q := Nat.mod_lt x hq.pos
      have hxq : (x : ℚ) = q * ((x / q : ℕ) : ℚ) + ((x % q : ℕ) : ℚ) := by
        exact_mod_cast h.symm
      have hm' : ((x % q : ℕ) : ℚ) < q := by exact_mod_cast hm
      rw [hxq, add_mul, mul_comm (q : ℚ), mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
      have : ((x % q : ℕ) : ℚ) * (q : ℚ)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hq0]; exact hm'
      linarith
    constructor
    · have e1 : ((x / q : ℕ) : ℚ) * Pr S ≥ ((x : ℚ) * (q : ℚ)⁻¹ - 1) * Pr S :=
        mul_le_mul_of_nonneg_right hfl2 hP0
      nlinarith
    · have e1 : ((x / q : ℕ) : ℚ) * Pr S ≤ ((x : ℚ) * (q : ℚ)⁻¹) * Pr S :=
        mul_le_mul_of_nonneg_right hfl1 hP0
      nlinarith

def Phi_eq_Psi (x m : ℕ) (hm : 0 < m) : Phi x m = Psi x m.primeFactors := by
  unfold Phi Psi
  congr 1
  apply Finset.filter_congr
  intro n _
  constructor
  · intro hc q hq hqn
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have h1 : q ∣ 1 := by have := Nat.dvd_gcd hqn hqm; rwa [hc] at this
    exact hqp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkn hkm
    exact h k (Nat.mem_primeFactors.mpr ⟨hk, hkm, hm.ne'⟩) hkn

def uB_le (k : ℕ) : uB k ≤ 2 ^ (k - 1) := by
  unfold uB; split_ifs with h
  · positivity
  · exact le_rfl

def Phi_le (x m : ℕ) (hm : 0 < m) :
    (Phi x m : ℚ) ≤ (x : ℚ) * (m.totient : ℚ) / m + 2 ^ (m.primeFactors.card - 1) := by
  rw [Phi_eq_Psi x m hm]
  have hS : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨h1, _⟩ := Psi_bounds m.primeFactors hS x
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : (x : ℚ) * (m.totient : ℚ) / m = x * Pr m.primeFactors := by
    rw [Nat.totient_eq_mul_prod_factors, Pr]; field_simp
  rw [ht]
  linarith [uB_le m.primeFactors.card]

end OMA.Aux177s

namespace OMA.Aux177s

open Finset

/-- odd-number tail, telescoping form -/
def odd_tail_aux (P : ℕ) (hP : 1 ≤ P) : ∀ N, P ≤ N →
    ∑ n ∈ Ioc P N, (if n % 2 = 1 then (1:ℚ)/(n:ℚ)^2 else 0)
      ≤ 1 / (2 * (P:ℚ)) - 1 / (2 * ((N + N % 2 : ℕ) : ℚ)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Ioc_self, sum_empty, sub_nonneg]
    have h1 : (0:ℚ) < P := by exact_mod_cast hP
    have h2 : (P:ℚ) ≤ ((P + P % 2 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right _ _
    apply one_div_le_one_div_of_le (by positivity) (by linarith)
  | succ N hPN ih =>
    rw [sum_Ioc_succ_top hPN]
    have hN1 : (1:ℚ) ≤ N := by exact_mod_cast le_trans hP hPN
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · have e1 : (N + 1) % 2 = 1 := by omega
      have e2 : N + N % 2 = N := by omega
      have e3 : N + 1 + (N + 1) % 2 = N + 2 := by omega
      rw [if_pos e1]
      rw [e2] at ih
      rw [e3]
      push_cast at ih ⊢
      have key : (1:ℚ) / ((N:ℚ) + 1) ^ 2 ≤ 1 / (2 * N) - 1 / (2 * ((N:ℚ) + 2)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    · have e1 : ¬ (N + 1) % 2 = 1 := by omega
      have e2 : N + N % 2 = N + 1 := by omega
      have e3 : N + 1 + (N + 1) % 2 = N + 1 := by omega
      rw [if_neg e1, e3]
      rw [e2] at ih
      linarith

def tail_le (P N : ℕ) (hP : 2 ≤ P) :
    ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 ≤ 1 / (2 * (P:ℚ)) := by
  have hPq : (0:ℚ) < P := by exact_mod_cast (by omega : 0 < P)
  rcases le_or_gt P N with hN | hN
  · have h1 : ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 ≤
        ∑ n ∈ Ioc P N, (if n % 2 = 1 then (1:ℚ)/(n:ℚ)^2 else 0) := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Ioc] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rcases hp.2.eq_two_or_odd with h | h
        · omega
        · exact h
      · intros; positivity
    have h2 := odd_tail_aux P (by omega) N hN
    have h3 : (0:ℚ) ≤ 1 / (2 * ((N + N % 2 : ℕ) : ℚ)) := by positivity
    linarith
  · rw [Ioc_eq_empty (by omega)]
    simp only [filter_empty, sum_empty]
    positivity

def card_odd_range (n : ℕ) : ((range n).filter (fun k => k % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

def card_primes_le (P : ℕ) :
    (((Finset.range (P+1)).filter Nat.Prime).card : ℚ) ≤ ((P:ℚ) + 3) / 2 := by
  have hsub : (Finset.range (P+1)).filter Nat.Prime ⊆
      insert 2 ((range (P+1)).filter (fun k => k % 2 = 1)) := by
    intro p hp
    simp only [mem_filter, mem_insert] at hp ⊢
    rcases hp.2.eq_two_or_odd with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hp.1, h⟩
  have h1 := card_le_card hsub
  have h2 := card_insert_le 2 ((range (P+1)).filter (fun k => k % 2 = 1))
  rw [card_odd_range] at h2
  have h3 : ((Finset.range (P+1)).filter Nat.Prime).card ≤ (P + 1) / 2 + 1 := le_trans h1 h2
  have h4 : 2 * ((Finset.range (P+1)).filter Nat.Prime).card ≤ P + 3 := by omega
  have h5 : (2:ℚ) * (((Finset.range (P+1)).filter Nat.Prime).card : ℚ) ≤ (P:ℚ) + 3 := by
    exact_mod_cast h4
  linarith

def dd (n : ℕ) : ℕ := (10 ^ 9 + n ^ 2 - 1) / n ^ 2

def inv_sq_le_dd (n : ℕ) (hn : 1 ≤ n) : (1:ℚ) / (n:ℚ) ^ 2 ≤ (dd n : ℚ) / 10 ^ 9 := by
  have hb : 0 < n ^ 2 := by positivity
  have hm := Nat.div_add_mod (10 ^ 9 + n ^ 2 - 1) (n ^ 2)
  have hr := Nat.mod_lt (10 ^ 9 + n ^ 2 - 1) hb
  have key : 10 ^ 9 ≤ dd n * n ^ 2 := by
    unfold dd
    generalize (10 ^ 9 + n ^ 2 - 1) / n ^ 2 = q at hm ⊢
    generalize (10 ^ 9 + n ^ 2 - 1) % n ^ 2 = r at hm hr
    rw [mul_comm]
    generalize n ^ 2 * q = t at hm ⊢
    generalize n ^ 2 = b at hm hr hb
    omega
  have hq : (10:ℚ) ^ 9 ≤ (dd n : ℚ) * (n:ℚ) ^ 2 := by exact_mod_cast key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def Sp : Finset ℕ := (range 301).filter
  (fun n => n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ (1 < n ∧ Nat.gcd n 30030 = 1))

def sum_dd_Sp : ∑ n ∈ Sp, dd n ≤ 451800000 := by decide +kernel

def prime_mem_Sp (p : ℕ) (hp : p.Prime) (h : p ≤ 300) : p ∈ Sp := by
  simp only [Sp, mem_filter, mem_range]
  refine ⟨by omega, ?_⟩
  by_cases hc : Nat.gcd p 30030 = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp.one_lt, hc⟩)))))
  · have hd : p ∣ 30030 := by
      rcases Nat.coprime_or_dvd_of_prime hp 30030 with h' | h'
      · exact absurd h' hc
      · exact h'
    have : (30030:ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) := by norm_num
    rw [this] at hd
    have q2 : Nat.Prime 2 := by norm_num
    have q3 : Nat.Prime 3 := by norm_num
    have q5 : Nat.Prime 5 := by norm_num
    have q7 : Nat.Prime 7 := by norm_num
    have q11 : Nat.Prime 11 := by norm_num
    have q13 : Nat.Prime 13 := by norm_num
    rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | hd
    · left; exact (Nat.prime_dvd_prime_iff_eq hp q2).mp h2
    rcases (Nat.Prime.dvd_mul hp).mp hd with h3 | hd
    · right; left; exact (Nat.prime_dvd_prime_iff_eq hp q3).mp h3
    rcases (Nat.Prime.dvd_mul hp).mp hd with h5 | hd
    · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp q5).mp h5
    rcases (Nat.Prime.dvd_mul hp).mp hd with h7 | hd
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp q7).mp h7
    rcases (Nat.Prime.dvd_mul hp).mp hd with h11 | h13
    · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp q11).mp h11
    · right; right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp q13).mp h13

def head_le : ∑ p ∈ (Finset.range 301).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 ≤ 4518 / 10000 := by
  have h1 : ∑ p ∈ (Finset.range 301).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 ≤ ∑ n ∈ Sp, (1:ℚ)/(n:ℚ)^2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_range] at hp
      exact prime_mem_Sp p hp.2 (by omega)
    · intros; positivity
  have h2 : ∑ n ∈ Sp, (1:ℚ)/(n:ℚ)^2 ≤ ∑ n ∈ Sp, (dd n : ℚ) / 10 ^ 9 := by
    apply sum_le_sum
    intro n hn
    have : 1 < n := by
      simp only [Sp, mem_filter] at hn
      omega
    exact inv_sq_le_dd n (by omega)
  have h3 : ∑ n ∈ Sp, (dd n : ℚ) / 10 ^ 9 ≤ 4518 / 10000 := by
    rw [← sum_div]
    have : ((∑ n ∈ Sp, dd n : ℕ) : ℚ) ≤ 451800000 := by exact_mod_cast sum_dd_Sp
    push_cast at this
    rw [div_le_iff₀ (by norm_num)]
    linarith
  linarith

def sum_primes_inv_sq_le (N : ℕ) :
    ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 ≤ 4535/10000 := by
  have hsub : (Finset.range (N+1)).filter Nat.Prime ⊆
      (Finset.range 301).filter Nat.Prime ∪ (Finset.Ioc 300 N).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range, mem_union, mem_Ioc] at hp ⊢
    by_cases h : p < 301
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩
  have hdisj : Disjoint ((Finset.range 301).filter Nat.Prime) ((Finset.Ioc 300 N).filter Nat.Prime) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_filter, mem_range, mem_Ioc] at ha hb
    omega
  have h1 : ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 ≤
      ∑ p ∈ (Finset.range 301).filter Nat.Prime ∪ (Finset.Ioc 300 N).filter Nat.Prime,
        (1:ℚ)/(p:ℚ)^2 :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_union hdisj] at h1
  have h2 := head_le
  have h3 := tail_le 300 N (by norm_num)
  rw [show (1:ℚ) / (2 * ((300:ℕ):ℚ)) = 1/600 by norm_num] at h3
  linarith

end OMA.Aux177s

namespace OMA.Aux177s

def rho (p : ℕ) : ℚ := if p ≤ 11 then ((p:ℚ) - 1)^6 / (8 * (p:ℚ)^5) else 1

def poly13 (x : ℚ) (hx : 13 ≤ x) : 8 * x ^ 5 ≤ (x - 1) ^ 6 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℚ, 0 ≤ t ∧ x = 13 + t := ⟨x - 13, by linarith, by ring⟩
  have h : (13 + t - 1) ^ 6 - 8 * (13 + t) ^ 5 =
      t^6 + 64*t^5 + 1640*t^4 + 21040*t^3 + 135280*t^2 + 350552*t + 15640 := by ring
  have : 0 ≤ t^6 + 64*t^5 + 1640*t^4 + 21040*t^3 + 135280*t^2 + 350552*t + 15640 := by
    positivity
  linarith

def rho_nonneg (p : ℕ) : 0 ≤ rho p := by
  unfold rho; split_ifs <;> positivity

def local_bound (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    rho p * ((p:ℚ) ^ k) ^ 5 * 8 ≤ (((p ^ (k - 1) * (p - 1) : ℕ) : ℚ)) ^ 6 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hx : (1:ℚ) ≤ p := by exact_mod_cast hp1
  simp only [Nat.add_sub_cancel]
  push_cast [Nat.cast_sub hp1]
  have hpow : (p:ℚ) ^ (5 * j) ≤ (p:ℚ) ^ (6 * j) := pow_le_pow_right₀ hx (by omega)
  have hp0 : (0:ℚ) < p := by linarith
  have e1 : (((p:ℚ) ^ (j + 1)) ^ 5) = (p:ℚ) ^ (5 * j) * (p:ℚ) ^ 5 := by
    rw [← pow_mul, ← pow_add]; ring_nf
  have e2 : ((p:ℚ) ^ j * ((p:ℚ) - 1)) ^ 6 = (p:ℚ) ^ (6 * j) * ((p:ℚ) - 1) ^ 6 := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [e1, e2]
  have hq : (0:ℚ) ≤ ((p:ℚ) - 1) ^ 6 := by positivity
  unfold rho
  split_ifs with h11
  · have h5 : (p:ℚ) ^ 5 ≠ 0 := by positivity
    have : ((p:ℚ) - 1) ^ 6 / (8 * (p:ℚ) ^ 5) * ((p:ℚ) ^ (5 * j) * (p:ℚ) ^ 5) * 8
        = (p:ℚ) ^ (5 * j) * ((p:ℚ) - 1) ^ 6 := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hpow hq
  · have h13 : 13 ≤ p := by
      by_contra hlt
      interval_cases p <;> first | omega | (norm_num at hp)
    have hx13 : (13:ℚ) ≤ p := by exact_mod_cast h13
    have := poly13 _ hx13
    have hpj : (0:ℚ) ≤ (p:ℚ) ^ (5 * j) := by positivity
    calc 1 * ((p:ℚ) ^ (5 * j) * (p:ℚ) ^ 5) * 8 = (p:ℚ) ^ (5 * j) * (8 * (p:ℚ) ^ 5) := by ring
      _ ≤ (p:ℚ) ^ (5 * j) * ((p:ℚ) - 1) ^ 6 := mul_le_mul_of_nonneg_left this hpj
      _ ≤ (p:ℚ) ^ (6 * j) * ((p:ℚ) - 1) ^ 6 := mul_le_mul_of_nonneg_right hpow hq

def phi_pow_six (m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, rho p) * (m:ℚ)^5 * 8 ^ m.primeFactors.card ≤
      ((m.totient : ℕ) : ℚ)^6 := by
  have hphi := Nat.totient_eq_prod_factorization hm
  have hmm : (m:ℚ) = ∏ p ∈ m.primeFactors, ((p:ℚ) ^ (m.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod]; push_cast; rfl
  rw [hphi, Finsupp.prod, Nat.support_factorization, hmm]
  push_cast
  rw [← Finset.prod_pow, Finset.card_eq_sum_ones, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    have := rho_nonneg p
    positivity
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ m.factorization p := by
      have := Nat.mem_primeFactors.mp hp
      exact (hpp.factorization_pos_of_dvd hm this.2.1)
    have := local_bound p (m.factorization p) hpp hk
    push_cast [Nat.cast_sub hpp.one_lt.le] at this
    have e : ((p - 1 : ℕ) : ℚ) = (p:ℚ) - 1 := by rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [e]; simpa using this

end OMA.Aux177s

namespace OMA.Aux177s

def R : ℕ := 23768741896345550770650537601358310
def sqfB (n : ℕ) : Bool := Nat.beq (Nat.gcd (n / Nat.gcd n R) (Nat.gcd n R)) 1
def okB (m a : ℕ) : Bool :=
  sqfB a && sqfB (m - a) && Nat.beq (Nat.gcd a m) 1 && Nat.blt 0 a && Nat.blt a m
noncomputable def chk (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih m v => okB m (v % 16) && ih (m + 1) (v / 16)) k

def chk_succ (k m v : ℕ) : chk (k + 1) m v = (okB m (v % 16) && chk k (m + 1) (v / 16)) := rfl

def chk_spec : ∀ k m v, chk k m v = true → ∀ i, i < k → ∃ a, okB (m + i) a = true := by
  intro k
  induction k with
  | zero => intro m v _ i hi; omega
  | succ k ih =>
    intro m v h i hi
    rw [chk_succ, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, by simpa using h.1⟩
    · obtain ⟨a, ha⟩ := ih (m + 1) (v / 16) h.2 i (by omega)
      exact ⟨a, by rw [show m + (i + 1) = m + 1 + i by omega]; exact ha⟩

def blk0 : chk 300 2 2224595547957977699448929927603889002185879844503629365147814149902473751146429022349938457991005634864407036257518850582138616718063612944639216567229010495215243056561190268999753449209064103256850367424260563173410423202177884002310797970350492133470245829744135059251623157794853108717573698121614696063135932746155723843478581601897437764279733391136465169 = true := by decide +kernel
def blk300 : chk 300 302 2224070081665851396986150880611542325910187871199004128017180054024389779251775719488619380656218523019714474214828483995203634550703068697815765020794708834297323503823857809928873813250834688097233663373980765182522910176939687407461885350862247528733425843358289221769692395479237770693870051183197358170077490914096127363205334328292029256689100328938840337 = true := by decide +kernel
def blk600 : chk 300 602 2224070017803899007066978055882688334529587883355021418801839669526318071926932383931280769803159253224151639479104350287377240019375149913601948658762499597554373079696652826340044799679260288215918962820132297720951095570276776284142182886909363330962711360205936421535849722462623985067743336269859021681591563748372573793031514247317944876817350610367361809 = true := by decide +kernel
def blk900 : chk 300 902 2224595483814020881953320212483296593204561981371590371501013492919349555338345461323873885444520534651491641825838927752806294439259722687344735527965472872327378516536797935730391878074004239851992791263521226595711159780620452201512187325570331902920965769842995840676607291595625975417037636600884133085452902197739519934509943004204059079010416861180403985 = true := by decide +kernel
def blk1200 : chk 300 1202 2224070081665851396986150877134298092353369110278226944827438487677669434063452789675414368144111394896756830310847533010968253267559069957520864853221826149686496269815905636388899897538479888131818977677379890014450551848199919364320318251018416378425218691500096008473207487470220391054798200620304062859341924612932386029198530734087148373255624436691837201 = true := by decide +kernel
def blk1500 : chk 300 1502 2224070017803899007066978055882688334526030031246103849338612198491350458404487196475053561774770679914024179693526988549023797557545486210204468148679512391505071333691661579607027100337582637476172387404693439880740193562497166763883416199501036578077417666221890932347923582902350717163115524372446728197701775092931594304785109036018973701039743374313206545 = true := by decide +kernel
def blk1800 : chk 300 1802 2224595483814020881654335514759105660888577238433628285991465027192182134362090805140008763228057062597471791850207571149903884374467359511143829648947707894260711515131384306300340129693553595517986650191765511469441597700505359001034688208379493933102749180932437559428974827301006849694929326042824942812442752280750108380589607800300009475092318059836547345 = true := by decide +kernel
def blk2100 : chk 300 2102 2224070081665851396986150877134298091553260056325920620435588748847959166079636316134231480381220501037357457357955574968222936288055164077538154167937545880144259310616080676460503212675722413328414328698240657744180631247913025501538312572163292209114122774636556592124822113454496566352522073413549956426800467015513530688199575623075437764970286448589742353 = true := by decide +kernel
def blk2400 : chk 300 2402 2224154174514727766233616997943819115467853368144887413935998948339112395126087677961443708942693675860258749553755207069465769718969529747551389654188489432413975024583966799635641953412640783853043251885047283746826736219126352051620078482554424849491057406051936437195262213776076150598701812176966244539732765736960504627942249823410646324165406318281176339 = true := by decide +kernel
def blk2700 : chk 300 2702 2224595483814143226309321208898049725676015649887234333305634845042109965881935279167412343675435424364930247449526646317008151537705688206707670099549208335181050432038693358408248791523815550600702493882724513712257248320726422771355503166076275464592871353009081224650078667673422647096777452275915836663917175580454947352327842548129886697808722982859776273 = true := by decide +kernel
def blk3000 : chk 300 3002 2224070081665851399151966858209534845149795917843578862085531789925688801847337649002077606188131114183246930558766898722522543742444408672341238777421233773461646573383837633528493979390373324168092207792485587157553074107105817947358421212201367161881384542206561651097774673309175447256408532625192286388871821623141328599501424009773536639446920350568358161 = true := by decide +kernel
def blk3300 : chk 300 3302 2224070017803899007066978057186654922413440446552361220563511068433832453554398748087838310397263545976944204061900470929609687817974460514757671995361437687586681544459522309333165505186618923640977924161377636182482545517824111120288088798102990356737949004049223674201787561770848743944697161299836573823977994282771434539854453446837125134412373824459846417 = true := by decide +kernel
def blk3600 : chk 300 3602 2224595483814025660742420893438107098787673640458744828594625334107717134984191310778233266048651412713179498521004691527142998165298020310420583755386156230065722029631109017794138263787508747515531024991896743634691453940510192365423667177946060112227213965006519223967356671219537730308687706750807707417451751602575855021636456503367338041927859229967851793 = true := by decide +kernel
def blk3900 : chk 300 3902 2224070081665851396986150877134298091544156958156619807941784121857388964014686239456072775335795593310672724184022930615224992153039925421064456418950359237613632111891363571225409811423531814877002785972002017650355337155391882659425741679570341650960712950295283209297471672530444682410113534006342823686574130894412864208104678592104208808562818478088724753 = true := by decide +kernel
def blk4200 : chk 300 4202 2224070017835341583398301450895279572785112190136030746256339850216010343266918973317510826431691343807689083419391655615030119744869375548346130212933986123642271576575582118394235152322965730662259590604794344016122782787228000104091052708048069020654152838737663656082061121671859723300672622911067113695283358733465914952103423014251000561681861551915873041 = true := by decide +kernel
def blk4500 : chk 300 4502 2224595483814020881654335514759105660888577238433616061683634087512803263770049376023007369028866810071527835787703097257489526198709032363668433984492200041259238312270404108605624389779713986504201017443188251263791204676647556900115737523099267944153893446692764986166337272038198936785810333412362410934960861335263180886852633377580251674449060479460516113 = true := by decide +kernel
def blk4800 : chk 300 4802 2224070081665851396986378761812441530563975805966441864314791048128236099978681171920222616575465431847415299045077329413060862912526137273949366055038766547872457664034728939499413001774076593691224390007725605088051956636605110388000608543691244325132907524570932995905431650724883822087042795951811829536991657636603087292569655615513684340479914780599329057 = true := by decide +kernel
def blk5100 : chk 300 5102 2224070018556563324538968398666574906847137293905710901637907790004954649607711144654112680160210486871734049980246772092302296008607456994384051840460409630590153614182661929246560393370591568021524595133757083010736981703602867771830824637573657448658925033356611783163536008013584372692542983174141765152057628083920588070024690893980296873756077864231449361 = true := by decide +kernel
def blk5400 : chk 300 5402 2224595483814025660742420893436408163419336551381023025413596669756435371602276298883560158431765992643243455669984330817240069422438217675170884620220076040284747267306074159102419529969240580180802189673773202347346744410466239089955301481649824978292784745332244256811921572051780865526497867093005972277400932927950874289998843452871432800233505806401741073 = true := by decide +kernel
def blk5700 : chk 300 5702 2224070081665851396986150880611542325910187871199004128017180054024389778414287796633931959688349724071300100287759081783227986351058139123540879717623504621071245969747670868892858493206253340142185498568839640194765752459703319983110326724267898888344445916097210583504413369266206153170760403216137840666484962498374349488283403124061829202735112156849709329 = true := by decide +kernel
def blk6000 : chk 300 6002 2224070017803899007066978055882688334526030031246103850748546084171328469491890799526040763983087210771801080113001961837428668018704731417336326967416860962661342739317308337564804088878762395520236438552265435530374703818542636603448029450655860603041839040425271770430621926671527854416731654431218117211904025566072804999921447295078659195080280662791500561 = true := by decide +kernel
def blk6300 : chk 300 6302 2224595484095902966741374810886230931146689581223269855190781594138374354136258006132823484645426839377745218373767366404859253326010918649655515068931302719444686895385954887976845786781033833727157095721664440731192413298795659538011989059957834355414379808069286484672412117991184206617515346816286755566863993433169845968754088284810993480831986472661885201 = true := by decide +kernel
def blk6600 : chk 300 6602 2224595547957977701315760210377906383730287749551982225756443088449795652038541699049502863782520007335473628848699212284330222733856602355986988128179370803680180404401514085359451169872288707273002636718001106518044262112062781934379240118602995174485310513636711065451115701300613960384061934884795486926607529953578817968873361778220449156552059075959005457 = true := by decide +kernel
def blk6900 : chk 98 6902 674924771170130854827407970556226415389315821993152416752772905252694040180789588833633022618327076997103223061951249 = true := by decide +kernel

def fin_ok (m : ℕ) (h2 : 2 ≤ m) (h : m < 7000) : ∃ a, okB m a = true := by
  if hm0 : m < 302 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk0 (m - 2) (by omega)
    exact ⟨a, by rwa [show 2 + (m - 2) = m by omega] at ha⟩
  else if hm300 : m < 602 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk300 (m - 302) (by omega)
    exact ⟨a, by rwa [show 302 + (m - 302) = m by omega] at ha⟩
  else if hm600 : m < 902 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk600 (m - 602) (by omega)
    exact ⟨a, by rwa [show 602 + (m - 602) = m by omega] at ha⟩
  else if hm900 : m < 1202 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk900 (m - 902) (by omega)
    exact ⟨a, by rwa [show 902 + (m - 902) = m by omega] at ha⟩
  else if hm1200 : m < 1502 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk1200 (m - 1202) (by omega)
    exact ⟨a, by rwa [show 1202 + (m - 1202) = m by omega] at ha⟩
  else if hm1500 : m < 1802 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk1500 (m - 1502) (by omega)
    exact ⟨a, by rwa [show 1502 + (m - 1502) = m by omega] at ha⟩
  else if hm1800 : m < 2102 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk1800 (m - 1802) (by omega)
    exact ⟨a, by rwa [show 1802 + (m - 1802) = m by omega] at ha⟩
  else if hm2100 : m < 2402 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk2100 (m - 2102) (by omega)
    exact ⟨a, by rwa [show 2102 + (m - 2102) = m by omega] at ha⟩
  else if hm2400 : m < 2702 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk2400 (m - 2402) (by omega)
    exact ⟨a, by rwa [show 2402 + (m - 2402) = m by omega] at ha⟩
  else if hm2700 : m < 3002 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk2700 (m - 2702) (by omega)
    exact ⟨a, by rwa [show 2702 + (m - 2702) = m by omega] at ha⟩
  else if hm3000 : m < 3302 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk3000 (m - 3002) (by omega)
    exact ⟨a, by rwa [show 3002 + (m - 3002) = m by omega] at ha⟩
  else if hm3300 : m < 3602 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk3300 (m - 3302) (by omega)
    exact ⟨a, by rwa [show 3302 + (m - 3302) = m by omega] at ha⟩
  else if hm3600 : m < 3902 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk3600 (m - 3602) (by omega)
    exact ⟨a, by rwa [show 3602 + (m - 3602) = m by omega] at ha⟩
  else if hm3900 : m < 4202 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk3900 (m - 3902) (by omega)
    exact ⟨a, by rwa [show 3902 + (m - 3902) = m by omega] at ha⟩
  else if hm4200 : m < 4502 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk4200 (m - 4202) (by omega)
    exact ⟨a, by rwa [show 4202 + (m - 4202) = m by omega] at ha⟩
  else if hm4500 : m < 4802 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk4500 (m - 4502) (by omega)
    exact ⟨a, by rwa [show 4502 + (m - 4502) = m by omega] at ha⟩
  else if hm4800 : m < 5102 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk4800 (m - 4802) (by omega)
    exact ⟨a, by rwa [show 4802 + (m - 4802) = m by omega] at ha⟩
  else if hm5100 : m < 5402 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk5100 (m - 5102) (by omega)
    exact ⟨a, by rwa [show 5102 + (m - 5102) = m by omega] at ha⟩
  else if hm5400 : m < 5702 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk5400 (m - 5402) (by omega)
    exact ⟨a, by rwa [show 5402 + (m - 5402) = m by omega] at ha⟩
  else if hm5700 : m < 6002 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk5700 (m - 5702) (by omega)
    exact ⟨a, by rwa [show 5702 + (m - 5702) = m by omega] at ha⟩
  else if hm6000 : m < 6302 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk6000 (m - 6002) (by omega)
    exact ⟨a, by rwa [show 6002 + (m - 6002) = m by omega] at ha⟩
  else if hm6300 : m < 6602 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk6300 (m - 6302) (by omega)
    exact ⟨a, by rwa [show 6302 + (m - 6302) = m by omega] at ha⟩
  else if hm6600 : m < 6902 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk6600 (m - 6602) (by omega)
    exact ⟨a, by rwa [show 6602 + (m - 6602) = m by omega] at ha⟩
  else if hm6900 : m < 7000 then
    obtain ⟨a, ha⟩ := chk_spec _ _ _ blk6900 (m - 6902) (by omega)
    exact ⟨a, by rwa [show 6902 + (m - 6902) = m by omega] at ha⟩
  else
    exfalso; omega

def R_sq_dec : ∀ p < 90, 2 ≤ p → R % (p * p) ≠ 0 := by decide +kernel

def R_div_dec : ∀ p < 90, 2 ≤ p → R % p = 0 ∨ ∃ d < p, 2 ≤ d ∧ p % d = 0 := by decide +kernel

def prime_dvd_R (p : ℕ) (hp : p.Prime) (h : p < 90) : p ∣ R := by
  rcases R_div_dec p h hp.two_le with h1 | ⟨d, hd, hd2, hpd⟩
  · exact Nat.dvd_of_mod_eq_zero h1
  · exfalso
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hpd)
    omega

def sqfB_sound (n : ℕ) (hn : 0 < n) (hlt : n < 7921) (h : sqfB n = true) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hple : p * p ≤ n := Nat.le_of_dvd hn hpp
  have hp89 : p < 90 := by nlinarith
  have hR := prime_dvd_R p hp hp89
  set g := Nat.gcd n R with hg
  have hpg : p ∣ g := Nat.dvd_gcd (dvd_trans (Dvd.intro _ rfl) hpp) hR
  have hgn : g ∣ n := Nat.gcd_dvd_left n R
  have hcop : Nat.gcd (n / g) g = 1 := by
    simpa [sqfB, ← hg] using h
  have hn_eq : n = g * (n / g) := (Nat.mul_div_cancel' hgn).symm
  by_cases hq : p ∣ n / g
  · have : p ∣ Nat.gcd (n / g) g := Nat.dvd_gcd hq hpg
    rw [hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · have hc : Nat.Coprime (p * p) (n / g) :=
      Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).mpr hq)
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hq)
    have h1 : p * p ∣ g * (n / g) := hn_eq ▸ hpp
    have h2 : p * p ∣ g := hc.dvd_of_dvd_mul_right h1
    have h3 : p * p ∣ R := dvd_trans h2 (Nat.gcd_dvd_right n R)
    exact R_sq_dec p hp89 hp.two_le (Nat.mod_eq_zero_of_dvd h3)

def okB_sound (m a : ℕ) (hm : m < 7000) (h : okB m a = true) :
    0 < a ∧ a < m ∧ Squarefree a ∧ Squarefree (m - a) ∧ Nat.Coprime a m := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h4, h5, sqfB_sound a h4 (by omega) h1, sqfB_sound (m - a) (by omega) (by omega) h2, h3⟩

def finite_part (m : ℕ) (h2 : 2 ≤ m) (h : m < 7000) :
    ∃ a, 0 < a ∧ a < m ∧ Squarefree a ∧ Squarefree (m - a) ∧ Nat.Coprime a m := by
  obtain ⟨a, ha⟩ := fin_ok m h2 h
  exact ⟨a, okB_sound m a h ha⟩

end OMA.Aux177s

namespace OMA.Aux177s

open Finset

def sig (P m : ℕ) : ℚ := ∑ p ∈ (Finset.range (P+1)).filter (fun p => p.Prime ∧ ¬ p ∣ m), (1:ℚ)/(p:ℚ)^2

def memU {m a : ℕ} : a ∈ (range m).filter (fun a => m.Coprime a) ↔ a < m ∧ m.Coprime a := by
  simp

def cardA_le_Phi (m p : ℕ) (hm : 2 ≤ m) (hp : p.Prime) :
    ((range m).filter (fun a => m.Coprime a ∧ p * p ∣ a)).card ≤ Phi ((m - 1) / (p * p)) m := by
  unfold Phi
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  apply Finset.card_le_card_of_injOn (fun a => a / (p * p))
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha
    obtain ⟨ham, hcop, hdvd⟩ := ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := Nat.coprime_zero_right m |>.mp hcop
      omega
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
    refine ⟨⟨?_, Nat.div_le_div_right (by omega)⟩, ?_⟩
    · obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ hpp]
      rcases k with _ | k
      · simp at ha0
      · omega
    · have hk : a / (p * p) ∣ a := Nat.div_dvd_of_dvd hdvd
      exact Nat.Coprime.coprime_dvd_left hk hcop.symm
  · intro a ha b hb hab
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    rw [← Nat.div_mul_cancel ha.2.2, ← Nat.div_mul_cancel hb.2.2, hab]

def Phi_le_self (x m : ℕ) : Phi x m ≤ x := by
  unfold Phi
  calc _ ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
    _ = x := by simp

def cardB_eq (m p : ℕ) (hm : 2 ≤ m) :
    ((range m).filter (fun a => m.Coprime a ∧ p * p ∣ m - a)).card =
      ((range m).filter (fun a => m.Coprime a ∧ p * p ∣ a)).card := by
  apply Finset.card_nbij' (fun a => m - a) (fun a => m - a)
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ham, hcop, hdvd⟩ := ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := Nat.coprime_zero_right m |>.mp hcop
      omega
    refine ⟨by omega, (Nat.coprime_self_sub_right ham.le).mpr hcop, hdvd⟩
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ham, hcop, hdvd⟩ := ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := Nat.coprime_zero_right m |>.mp hcop
      omega
    refine ⟨by omega, (Nat.coprime_self_sub_right ham.le).mpr hcop, ?_⟩
    rwa [Nat.sub_sub_self ham.le]
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha
    exact Nat.sub_sub_self ha.1.le
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha
    exact Nat.sub_sub_self ha.1.le

def count_lemma (m P : ℕ) (hm : 2 ≤ m) (hP : 2 ≤ P)
    (h : 2 * (m.totient : ℚ) * sig P m + 2 ^ m.primeFactors.card * (((P:ℚ) + 3) / 2)
      + (m:ℚ) / P < m.totient) :
    ∃ a, 0 < a ∧ a < m ∧ Squarefree a ∧ Squarefree (m - a) ∧ Nat.Coprime a m := by
  by_contra hno
  push Not at hno
  set U := (range m).filter (fun a => m.Coprime a) with hU
  set Ps := (range (m+1)).filter (fun p => p.Prime ∧ ¬ p ∣ m) with hPs
  let A : ℕ → Finset ℕ := fun p => (range m).filter (fun a => m.Coprime a ∧ p * p ∣ a)
  let B : ℕ → Finset ℕ := fun p => (range m).filter (fun a => m.Coprime a ∧ p * p ∣ m - a)
  have hsub : U ⊆ Ps.biUnion (fun p => A p ∪ B p) := by
    intro a ha
    rw [hU, memU] at ha
    obtain ⟨ham, hcop⟩ := ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := Nat.coprime_zero_right m |>.mp hcop
      omega
    have hc : Nat.Coprime a m := hcop.symm
    have hns : ¬ (Squarefree a ∧ Squarefree (m - a)) := by
      rintro ⟨h1, h2⟩
      exact hno a (Nat.pos_of_ne_zero ha0) ham h1 h2 hc
    rw [mem_biUnion]
    by_cases hsa : Squarefree a
    · have hsb : ¬ Squarefree (m - a) := fun h' => hns ⟨hsa, h'⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hsb
      push Not at hsb
      obtain ⟨p, hp, hpd⟩ := hsb
      have hpm : ¬ p ∣ m := by
        intro hpm
        have h1 : p ∣ m - a := dvd_trans (Dvd.intro _ rfl) hpd
        have h2 : p ∣ a := by
          have := Nat.dvd_sub hpm h1
          rwa [Nat.sub_sub_self ham.le] at this
        have h3 : p ∣ Nat.gcd a m := Nat.dvd_gcd h2 hpm
        rw [hc.gcd_eq_one] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      have hle : p * p ≤ m - a := Nat.le_of_dvd (by omega) hpd
      have hsl : m - a ≤ m := Nat.sub_le m a
      refine ⟨p, ?_, ?_⟩
      · rw [hPs, mem_filter, mem_range]
        exact ⟨by nlinarith [hp.two_le], hp, hpm⟩
      · rw [mem_union]; right
        simp only [B, mem_filter, mem_range]
        exact ⟨ham, hcop, hpd⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsa
      push Not at hsa
      obtain ⟨p, hp, hpd⟩ := hsa
      have hpm : ¬ p ∣ m := by
        intro hpm
        have h2 : p ∣ a := dvd_trans (Dvd.intro _ rfl) hpd
        have h3 : p ∣ Nat.gcd a m := Nat.dvd_gcd h2 hpm
        rw [hc.gcd_eq_one] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      have hle : p * p ≤ a := Nat.le_of_dvd (by omega) hpd
      refine ⟨p, ?_, ?_⟩
      · rw [hPs, mem_filter, mem_range]
        exact ⟨by nlinarith [hp.two_le], hp, hpm⟩
      · rw [mem_union]; left
        simp only [A, mem_filter, mem_range]
        exact ⟨ham, hcop, hpd⟩
  -- card bound
  have hcardU : (U.card : ℚ) ≤ ∑ p ∈ Ps, 2 * ((A p).card : ℚ) := by
    have h1 : U.card ≤ ∑ p ∈ Ps, (A p ∪ B p).card :=
      le_trans (card_le_card hsub) card_biUnion_le
    have h2 : ∑ p ∈ Ps, (A p ∪ B p).card ≤ ∑ p ∈ Ps, 2 * (A p).card := by
      apply sum_le_sum
      intro p _
      calc (A p ∪ B p).card ≤ (A p).card + (B p).card := card_union_le _ _
        _ = 2 * (A p).card := by rw [show (B p).card = (A p).card from cardB_eq m p hm]; ring
    have h3 := le_trans h1 h2
    exact_mod_cast h3
  have hUphi : (U.card : ℚ) = m.totient := by rw [hU, Nat.totient]
  have hm0 : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hω : 1 ≤ m.primeFactors.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Nat.primeFactors_eq_empty]
    omega
  have hpow : (2:ℚ) * 2 ^ (m.primeFactors.card - 1) = 2 ^ m.primeFactors.card := by
    rw [← pow_succ']; congr 1; omega
  -- per-prime bounds
  have hAsmall : ∀ p ∈ Ps, 2 * ((A p).card : ℚ) ≤
      2 * (m.totient : ℚ) * (1 / (p:ℚ)^2) + 2 ^ m.primeFactors.card := by
    intro p hp
    rw [hPs, mem_filter] at hp
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.2.1.pos
    have h1 : ((A p).card : ℚ) ≤ Phi ((m - 1) / (p * p)) m := by exact_mod_cast cardA_le_Phi m p hm hp.2.1
    have h2 := Phi_le ((m - 1) / (p * p)) m (by omega)
    have h3 : (((m - 1) / (p * p) : ℕ) : ℚ) ≤ (m:ℚ) / (p:ℚ)^2 := by
      calc (((m - 1) / (p * p) : ℕ) : ℚ) ≤ (((m - 1 : ℕ)) : ℚ) / ((p * p : ℕ) : ℚ) := Nat.cast_div_le
        _ ≤ (m:ℚ) / (p:ℚ)^2 := by
          rw [Nat.cast_mul, ← sq]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le m 1
    have htot : (0:ℚ) ≤ m.totient := by positivity
    have h4 : (((m - 1) / (p * p) : ℕ) : ℚ) * (m.totient : ℚ) / m ≤ (m.totient : ℚ) * (1 / (p:ℚ)^2) := by
      rw [div_le_iff₀ hm0]
      calc (((m - 1) / (p * p) : ℕ) : ℚ) * (m.totient : ℚ) ≤ ((m:ℚ) / (p:ℚ)^2) * m.totient :=
            mul_le_mul_of_nonneg_right h3 htot
        _ = (m.totient : ℚ) * (1 / (p:ℚ)^2) * m := by field_simp
    nlinarith [hpow]
  have hAlarge : ∀ p ∈ Ps, 2 * ((A p).card : ℚ) ≤ 2 * (m:ℚ) * (1 / (p:ℚ)^2) := by
    intro p hp
    rw [hPs, mem_filter] at hp
    have h1 : (A p).card ≤ (m - 1) / (p * p) :=
      le_trans (cardA_le_Phi m p hm hp.2.1) (Phi_le_self _ _)
    have h1' : ((A p).card : ℚ) ≤ (((m - 1) / (p * p) : ℕ) : ℚ) := by exact_mod_cast h1
    have h3 : (((m - 1) / (p * p) : ℕ) : ℚ) ≤ (m:ℚ) / (p:ℚ)^2 := by
      calc (((m - 1) / (p * p) : ℕ) : ℚ) ≤ (((m - 1 : ℕ)) : ℚ) / ((p * p : ℕ) : ℚ) := Nat.cast_div_le
        _ ≤ (m:ℚ) / (p:ℚ)^2 := by
          rw [Nat.cast_mul, ← sq]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le m 1
    have : (m:ℚ) / (p:ℚ)^2 = (m:ℚ) * (1 / (p:ℚ)^2) := by ring
    linarith
  rw [← sum_filter_add_sum_filter_not Ps (fun p => p ≤ P)] at hcardU
  have hS1 : ∑ p ∈ Ps.filter (fun p => p ≤ P), 2 * ((A p).card : ℚ) ≤
      2 * (m.totient : ℚ) * sig P m + 2 ^ m.primeFactors.card * (((P:ℚ) + 3) / 2) := by
    have hsubP : Ps.filter (fun p => p ≤ P) ⊆ (range (P+1)).filter (fun p => p.Prime ∧ ¬ p ∣ m) := by
      intro p hp
      simp only [hPs, mem_filter, mem_range] at hp ⊢
      exact ⟨by omega, hp.1.2⟩
    have hsubP2 : Ps.filter (fun p => p ≤ P) ⊆ (range (P+1)).filter Nat.Prime := by
      intro p hp
      simp only [hPs, mem_filter, mem_range] at hp ⊢
      exact ⟨by omega, hp.1.2.1⟩
    calc _ ≤ ∑ p ∈ Ps.filter (fun p => p ≤ P),
          (2 * (m.totient : ℚ) * (1 / (p:ℚ)^2) + 2 ^ m.primeFactors.card) :=
          sum_le_sum (fun p hp => hAsmall p (mem_filter.mp hp).1)
      _ = 2 * (m.totient : ℚ) * ∑ p ∈ Ps.filter (fun p => p ≤ P), (1 / (p:ℚ)^2)
          + ((Ps.filter (fun p => p ≤ P)).card : ℚ) * 2 ^ m.primeFactors.card := by
          rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ 2 * (m.totient : ℚ) * sig P m + 2 ^ m.primeFactors.card * (((P:ℚ) + 3) / 2) := by
          have e1 : ∑ p ∈ Ps.filter (fun p => p ≤ P), (1 / (p:ℚ)^2) ≤ sig P m :=
            sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => by positivity)
          have e2 : ((Ps.filter (fun p => p ≤ P)).card : ℚ) ≤ ((P:ℚ) + 3) / 2 :=
            le_trans (by exact_mod_cast card_le_card hsubP2) (card_primes_le P)
          have htot : (0:ℚ) ≤ m.totient := by positivity
          have hw : (0:ℚ) ≤ 2 ^ m.primeFactors.card := by positivity
          nlinarith
  have hS2 : ∑ p ∈ Ps.filter (fun p => ¬ p ≤ P), 2 * ((A p).card : ℚ) ≤ (m:ℚ) / P := by
    have hsub2 : Ps.filter (fun p => ¬ p ≤ P) ⊆ (Ioc P m).filter Nat.Prime := by
      intro p hp
      simp only [hPs, mem_filter, mem_range, mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.1.2.1⟩
    have ht := tail_le P m hP
    have hP0 : (0:ℚ) < P := by exact_mod_cast (by omega : 0 < P)
    calc _ ≤ ∑ p ∈ Ps.filter (fun p => ¬ p ≤ P), 2 * (m:ℚ) * (1 / (p:ℚ)^2) :=
          sum_le_sum (fun p hp => hAlarge p (mem_filter.mp hp).1)
      _ = 2 * (m:ℚ) * ∑ p ∈ Ps.filter (fun p => ¬ p ≤ P), (1 / (p:ℚ)^2) := by rw [mul_sum]
      _ ≤ 2 * (m:ℚ) * (1 / (2 * (P:ℚ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)) ht
      _ = (m:ℚ) / P := by field_simp
  linarith

end OMA.Aux177s

namespace OMA.Aux177s


def small : Finset ℕ := {2, 3, 5, 7, 11, 13}
def ST (T : Finset ℕ) : ℚ := ∑ p ∈ T, (1:ℚ)/(p:ℚ)^2
def cc (T : Finset ℕ) : ℚ := 1 - 2 * (4535/10000 - ST T)
def CC (T : Finset ℕ) : ℚ := ∏ p ∈ T, rho p

def numeric : ∀ T ∈ small.powerset, (2 + 4 * cc T)^3 ≤ cc T ^ 6 * CC T * 7000^2 := by
  decide +kernel

def small_prime : ∀ p ∈ small, p.Prime := by
  intro p hp
  simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def small_le : ∀ p ∈ small, p ≤ 13 := by
  intro p hp
  simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
  omega

def ST_small : ST small ≤ 4400/10000 := by
  simp only [ST, small]; norm_num

def sig_le (P m : ℕ) : sig P m ≤ 4535/10000 - ST (small.filter (· ∣ m)) := by
  set T := small.filter (· ∣ m)
  set A := (Finset.range (P+1)).filter (fun p => p.Prime ∧ ¬ p ∣ m)
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro p hA hT
    simp only [A, T, Finset.mem_filter] at hA hT
    exact hA.2.2 hT.2
  have hsub : A ∪ T ⊆ (Finset.range (max P 13 + 1)).filter Nat.Prime := by
    intro p hp
    simp only [A, T, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with h | h
    · exact ⟨by omega, h.2.1⟩
    · exact ⟨by have := small_le p h.1; omega, small_prime p h.1⟩
  have h1 : ∑ p ∈ A ∪ T, (1:ℚ)/(p:ℚ)^2 ≤
      ∑ p ∈ (Finset.range (max P 13 + 1)).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_union hdisj] at h1
  have h2 := sum_primes_inv_sq_le (max P 13)
  simp only [sig, ST]
  linarith

def rho_eq_one (p : ℕ) (h : ¬ p ≤ 11) : rho p = 1 := by simp [rho, h]

def prod_rho_eq (m : ℕ) (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, rho p = CC (small.filter (· ∣ m)) := by
  have e1 : ∏ p ∈ m.primeFactors.filter (· ≤ 11), rho p = ∏ p ∈ m.primeFactors, rho p :=
    Finset.prod_filter_of_ne (fun p _ h => by by_contra h'; exact h (rho_eq_one p h'))
  have e2 : ∏ p ∈ (small.filter (· ∣ m)).filter (· ≤ 11), rho p =
      ∏ p ∈ small.filter (· ∣ m), rho p :=
    Finset.prod_filter_of_ne (fun p _ h => by by_contra h'; exact h (rho_eq_one p h'))
  have e3 : m.primeFactors.filter (· ≤ 11) = (small.filter (· ∣ m)).filter (· ≤ 11) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpm, _⟩, h11⟩
      refine ⟨⟨?_, hpm⟩, h11⟩
      simp only [small, Finset.mem_insert, Finset.mem_singleton]
      interval_cases p <;> first | omega | (norm_num at hp)
    · rintro ⟨⟨hs, hpm⟩, h11⟩
      exact ⟨⟨small_prime p hs, hpm, hm⟩, h11⟩
  rw [CC, ← e1, ← e2, e3]

set_option maxHeartbeats 1000000 in
def big_part (m : ℕ) (hm : 7000 ≤ m)
    (count : ∀ P : ℕ, 2 ≤ P →
      2 * (m.totient : ℚ) * sig P m + 2 ^ m.primeFactors.card * (((P:ℚ) + 3) / 2) + (m:ℚ) / P < m.totient →
      ∃ a, 0 < a ∧ a < m ∧ Squarefree a ∧ Squarefree (m - a) ∧ Nat.Coprime a m) :
    ∃ a, 0 < a ∧ a < m ∧ Squarefree a ∧ Squarefree (m - a) ∧ Nat.Coprime a m := by
  have hm0 : m ≠ 0 := by omega
  set T := small.filter (· ∣ m) with hT
  have hTs : T ∈ small.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  set c := cc T with hc
  set C := CC T with hC
  set F : ℚ := (m.totient : ℚ) with hF
  set W : ℚ := 2 ^ m.primeFactors.card with hW
  set M : ℚ := (m : ℚ) with hM
  have hSTnn : 0 ≤ ST T := Finset.sum_nonneg (fun _ _ => by positivity)
  have hSTle : ST T ≤ ST small :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hSTs := ST_small
  have hc0 : 9/100 ≤ c := by simp only [hc, cc]; linarith
  have hc1 : c ≤ 1 := by simp only [hc, cc]; linarith
  have hCnn : 0 ≤ C := Finset.prod_nonneg (fun p _ => rho_nonneg p)
  have hM7 : (7000:ℚ) ≤ M := by simp only [hM]; exact_mod_cast hm
  have hFpos : 0 < F := by
    simp only [hF]; exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hFle : F ≤ M := by simp only [hF, hM]; exact_mod_cast Nat.totient_le m
  have hW0 : 0 < W := by positivity
  -- (4)
  have h6 := phi_pow_six m hm0
  rw [prod_rho_eq m hm0, ← hC] at h6
  have hnum := numeric T hTs
  rw [← hc, ← hC] at hnum
  have h8 : (8:ℚ) ^ m.primeFactors.card = W ^ 3 := by
    rw [hW, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h8] at h6
  change C * M ^ 5 * W ^ 3 ≤ F ^ 6 at h6
  have hK : (2 + 4 * c) * W * M ≤ (c * F) ^ 2 := by
    have hA : ((2 + 4 * c) * W * M) ^ 3 ≤ ((c * F) ^ 2) ^ 3 := by
      have hc6 : 0 ≤ c ^ 6 := by positivity
      have step1 : (2 + 4 * c) ^ 3 * M ^ 2 ≤ c ^ 6 * C * 7000 ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have step2 : c ^ 6 * C * 7000 ^ 2 ≤ c ^ 6 * C * M ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      have step3 : c ^ 6 * (C * M ^ 5 * W ^ 3) ≤ c ^ 6 * F ^ 6 :=
        mul_le_mul_of_nonneg_left h6 hc6
      have e1 : ((2 + 4 * c) * W * M) ^ 3 = (2 + 4 * c) ^ 3 * M ^ 2 * (M * W ^ 3) := by ring
      have e2 : ((c * F) ^ 2) ^ 3 = c ^ 6 * F ^ 6 := by ring
      have e3 : c ^ 6 * (C * M ^ 5 * W ^ 3) = (c ^ 6 * C * M ^ 2 * M ^ 2) * (M * W ^ 3) := by ring
      have hMW : 0 ≤ M * W ^ 3 := by positivity
      rw [e1, e2]
      calc (2 + 4 * c) ^ 3 * M ^ 2 * (M * W ^ 3)
          ≤ (c ^ 6 * C * M ^ 2 * M ^ 2) * (M * W ^ 3) := by
            apply mul_le_mul_of_nonneg_right _ hMW
            nlinarith [mul_le_mul_of_nonneg_right step2 (sq_nonneg M)]
        _ = c ^ 6 * (C * M ^ 5 * W ^ 3) := e3.symm
        _ ≤ c ^ 6 * F ^ 6 := step3
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hA
  -- (5)
  set y := c * F with hy
  have hy0 : 0 < y := by positivity
  have hycm : y ≤ c * M := mul_le_mul_of_nonneg_left hFle (by linarith)
  have hyM : y ≤ M := le_trans hycm (by nlinarith)
  set x : ℚ := 2 * M / y with hx
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ hy0]; linarith
  set P := ⌈x⌉₊ with hP
  have hPx : x ≤ (P : ℚ) := Nat.le_ceil x
  have hPlt : (P : ℚ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hP2 : 2 ≤ P := by
    have : (2:ℚ) ≤ P := le_trans hx2 hPx
    exact_mod_cast this
  apply count P hP2
  have hPpos : (0:ℚ) < P := by linarith
  have hs := sig_le P m
  rw [← hT] at hs
  have hsig : 2 * F * sig P m ≤ F - y := by
    have : 2 * F * sig P m ≤ 2 * F * (4535/10000 - ST T) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have e : 2 * F * (4535/10000 - ST T) = F - y := by
      simp only [hy, hc, cc]; ring
    linarith
  have hxy : x * y = 2 * M := by rw [hx]; field_simp
  have hmP : M / P ≤ y / 2 := by
    rw [div_le_iff₀ hPpos]
    have h1 : y / 2 * x ≤ y / 2 * P := mul_le_mul_of_nonneg_left hPx (by linarith)
    have h2 : y / 2 * x = M := by linear_combination hxy / 2
    linarith
  have hWP : W * (((P:ℚ) + 3) / 2) < y / 2 := by
    have h1 : W * (((P:ℚ) + 3) / 2) < W * ((x + 4) / 2) := by
      apply mul_lt_mul_of_pos_left _ hW0; linarith
    have h2 : W * ((x + 4) / 2) ≤ y / 2 := by
      have hWy : 4 * W * y ≤ 4 * W * (c * M) := mul_le_mul_of_nonneg_left hycm (by linarith)
      have e : (2 + 4 * c) * W * M = 2 * W * M + 4 * W * (c * M) := by ring
      have key : 2 * W * M + 4 * W * y ≤ y ^ 2 := by linarith
      have e2 : W * ((x + 4) / 2) * y = (2 * W * M + 4 * W * y) / 2 := by
        linear_combination (W / 2) * hxy
      have : W * ((x + 4) / 2) * y ≤ y / 2 * y := by
        rw [e2]; nlinarith
      exact le_of_mul_le_mul_right this hy0
    linarith
  change 2 * F * sig P m + W * (((P:ℚ) + 3) / 2) + M / P < F
  linarith

end OMA.Aux177s

namespace OMA.Aux177s

def sum2 : OMA.Aux176b.Sum2 := by
  intro m hm
  have key : ∃ a, 0 < a ∧ a < m ∧ Squarefree a ∧ Squarefree (m - a) ∧ Nat.Coprime a m := by
    by_cases h : m < 7000
    · exact finite_part m hm h
    · exact big_part m (by omega) (fun P hP hh => count_lemma m P hm hP hh)
  obtain ⟨a, ha0, ham, hsa, hsb, hc⟩ := key
  exact ⟨a, m - a, by omega, hsa, hsb, (Nat.coprime_sub_self_right ham.le).mpr hc⟩

end OMA.Aux177s

theorem OMA.solution : type_of% @OMA.S_oeis_a379260.main :=
  OMA.Aux176b.reduction OMA.Aux177s.sum2
