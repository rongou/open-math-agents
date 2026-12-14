import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H2_R2
import Mathlib

/-!
# Necessary prime divisors of an ordinary powerful core

The simple prime 3 exhausts the binary contribution at 3. The remaining
simple primes have a private descending path to a terminal. A terminal
with nontrivial odd successor part draws all its odd primes from the
fixed core. The reciprocal sum bound forces mass above 1/39. Factoring
the binary seed after removing its unique factor of three supplies a
prime at least 43 that is congruent to 19 modulo 24. This forces at least
two repeated prime divisors.

The product inequalities use the finite path lemma of the merged
Erdos1052.R1.H2.R1 reduction, the simple-source identities in PR #46665,
and the signed Euler estimate in PR #95817. The four small Mersenne
primes and their geometric tail come from the merged path reduction.
The seed test uses the merged parent’s odd_seed_residue lemma.
-/

namespace SparseSeedBase
open Finset

/-- The full identity, before assuming that the simple prime divides the seed. -/
theorem source_budget {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (2^a+1).factorization s + K.factorization s + (∑ p ∈ S,(1+p).factorization s) = 1 := by
  have h2 : ¬ s ∣ 2 := fun h => (hpr s hs).2
    (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hbase : ¬ s ∣ 2*(2^a*c) := fun h => ((hpr s hs).1.dvd_mul.mp h).elim h2 (hpr s hs).2
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have one : (∏ p ∈ S,p).factorization s = 1 := by
    rw [Nat.factorization_prod (fun p hp => (hpr p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by rw [(hpr p hp).1.factorization, Finsupp.single_apply])]
    simp [hs]
  have v := congrArg (fun n : ℕ => n.factorization s) bal
  change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization s =
    (2*(2^a*c)*(∏ p ∈ S,p)).factorization s at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
    Nat.factorization_mul (by positivity : (2^a+1:ℕ)≠0) hK] at v
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hbase, one, zero_add,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] using v

/-- A simple seed prime occurs once in the seed and never in a shift or the core factor. -/
theorem seed_source_exclusive {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : s ∣ 2^a+1) :
    (2^a+1).factorization s = 1 ∧ ¬ s ∣ K ∧ ∀ p ∈ S, ¬ s ∣ 1+p := by
  have v := source_budget ha hc hK hs hpr bal
  have hp := (hpr s hs).1
  have pos := hp.factorization_pos_of_dvd (by positivity) hd
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have := hp.factorization_pos_of_dvd hK h
    omega
  · intro p hps h
    have low := single_le_sum (f:=fun q : ℕ => (1+q).factorization s) (fun _ _ => Nat.zero_le _) hps
    have pos' := hp.factorization_pos_of_dvd (by omega : 1+p≠0) h
    omega

/-- A simple vertex with a shift predecessor has only one such predecessor. -/
theorem source_parent_unique {s p q : ℕ} {S : Finset ℕ}
    (hB : (∑ t ∈ S,(1+t).factorization s) ≤ 1) (hs : s.Prime)
    (hp : p ∈ S) (hq : q ∈ S) (hdp : s ∣ 1+p) (hdq : s ∣ 1+q) : p=q := by
  by_contra h
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have cost := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization s)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair h] at cost
  have cp := hs.factorization_pos_of_dvd (by omega : 1+p≠0) hdp
  have cq := hs.factorization_pos_of_dvd (by omega : 1+q≠0) hdq
  omega

end SparseSeedBase

namespace SparsePathBase
open Finset

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

-- Section 2. Structure of the balance equation (E) with a kernel K supported on N.

end SparsePathBase

namespace ThinDonorParity

open Finset

/-- The residue of the odd part fixes the parity of the exponent of two. -/
theorem exponent_parity {q k u : ℕ} (hq : q%3=1) (shape : q+1=2^k*u) :
    (u%3=1 ∧ k%2=1) ∨ (u%3=2 ∧ k%2=0) := by
  have clock (j : ℕ) : 2^(2*j)%3=1 := by
    rw [pow_mul]
    change 4^j ≡ 1 [MOD 3]
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  have res : (2^k*u)%3=2 := by rw [← shape]; omega
  rw [Nat.mul_mod] at res
  by_cases h : k%2=0
  · have ke : k=2*(k/2) := by omega
    have e : 2^k%3=1 := ke ▸ clock (k/2)
    rw [e] at res
    right; omega
  · have ke : k=2*(k/2)+1 := by omega
    have e : 2^k%3=2 := by rw [ke, pow_succ, Nat.mul_mod, clock]
    rw [e] at res
    left; omega

private theorem quarter_sum (I : Finset ℕ) : ∑ j ∈ I, (1/4:ℚ)^j ≤ 4/3 := by
  let M := I.sup id + 1
  have sub : I ⊆ range M := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  calc
    _ ≤ ∑ j ∈ range M, (1/4:ℚ)^j :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (1/4:ℚ)^0 / (1-1/4) := by
      rw [range_eq_Ico]
      exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 4/3 := by norm_num

theorem row_mass (Q : Finset ℕ) (j : ℕ → ℕ) {r : ℕ} (pos : 0<r)
    (form : ∀ q ∈ Q, q+1=4^(j q)*r) :
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ 8/(3*(r:ℚ)) := by
  have inj : ∀ a ∈ Q, ∀ b ∈ Q, j a=j b → a=b := by
    intro a ha b hb eq
    exact Nat.add_right_cancel ((form a ha).trans (by simpa only [eq] using (form b hb).symm))
  have hpos : (0:ℚ)<r := by exact_mod_cast pos
  calc
    _ = ∑ i ∈ Q.image j, (2/(r:ℚ))*(1/4:ℚ)^i := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro q hq
      have eq : (q:ℚ)+1=4^(j q)*(r:ℚ) := by exact_mod_cast form q hq
      rw [eq, one_div_pow]
      field_simp
    _ = (2/(r:ℚ)) * ∑ i ∈ Q.image j, (1/4:ℚ)^i := (mul_sum ..).symm
    _ ≤ (2/(r:ℚ))*(4/3) := mul_le_mul_of_nonneg_left (quarter_sum _) (by positivity)
    _ = 8/(3*(r:ℚ)) := by ring

/-- A finite collection with one fixed odd part satisfies the split geometric bound. -/
theorem fiber (Q : Finset ℕ) (k : ℕ → ℕ) {u : ℕ} (hu : 0<u)
    (spec : ∀ q ∈ Q, 0<k q ∧ q%3=1 ∧ q+1=2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ (if u%3=1 then 4/3 else 2/3) * (1/(u:ℚ)) := by
  let start : ℕ := if u%3=1 then 1 else 2
  let j (q : ℕ) := (k q-start)/2
  have form (q : ℕ) (hq : q∈Q) : q+1=4^(j q)*(2^start*u) := by
    obtain ⟨hk,hr,hs⟩ := spec q hq
    have phases := exponent_parity hr hs
    have eq : k q=2*j q+start := by
      dsimp only [j,start]
      split <;> omega
    calc
      _ = 2^(k q)*u := hs
      _ = 2^(2*j q+start)*u := by rw [← eq]
      _ = 4^(j q)*(2^start*u) := by rw [pow_add, pow_mul]; ring
  have h := row_mass Q j (by positivity : 0<2^start*u) form
  refine h.trans (le_of_eq ?_)
  have up : (0:ℚ)<u := by exact_mod_cast hu
  dsimp only [start]
  split <;> push_cast <;> norm_num <;> ring

/-- Sum the losses over the distinct odd parts present in the finite set of leaves. -/
theorem split_mass (L : Finset ℕ) (u k : ℕ → ℕ)
    (spec : ∀ q ∈ L, 0<u q ∧ 0<k q ∧ q%3=1 ∧ q+1=2^(k q)*u q) :
    ∑ q ∈ L, 2/((q:ℚ)+1) ≤
      ∑ d ∈ L.image u, (if d%3=1 then 4/3 else 2/3)*(1/(d:ℚ)) := by
  rw [← sum_fiberwise_of_maps_to (g:=u) (t:=L.image u) (fun q hq => mem_image_of_mem _ hq)]
  apply sum_le_sum
  intro d hd
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
  apply fiber _ k (spec r hr).1
  intro q hq
  rcases mem_filter.mp hq with ⟨hql,eq⟩
  simpa only [← eq] using (spec q hql).2

end ThinDonorParity

namespace ThinSignedEuler

open Finset

def weight (A B : ℚ) (u : ℕ) : ℚ := if u%3=1 then A else B

/-- The real-valued character modulo three, with rational codomain. -/
def chi3 (u : ℕ) : ℚ := if u%3=1 then 1 else if u%3=2 then -1 else 0

/-- Extending a smooth number by all powers of p transforms its two initial weights. -/
private def liftWeight (p : ℕ) (A B : ℚ) : ℚ :=
  (A + (1/(p:ℚ)) * (if p%3=1 then A else B)) / (1-(1/(p:ℚ))^2)

private theorem periodic_sum (x : ℚ) (x0 : 0≤x) (x1 : x<1)
    (f : ℕ→ℚ) (f0 : ∀ n, 0≤f n) (period : ∀ n, f (n+2)=f n) (J : Finset ℕ) :
    ∑ n∈J,f n*x^n ≤ (f 0+x*f 1)/(1-x^2) := by
  let H (n : ℕ) := (f n+x*f (n+1))/(1-x^2)
  have dpos : 0<1-x^2 := by nlinarith [mul_pos (sub_pos.mpr x1) (show 0<1+x by linarith)]
  have step (n : ℕ) : H n = f n+x*H (n+1) := by
    dsimp only [H]
    rw [period n]
    field_simp [dpos.ne']
    ring
  have telescope (M : ℕ) : (∑ n∈range M,f n*x^n)+H M*x^M=H 0 := by
    induction M with
    | zero => simp
    | succ m ih =>
      calc
        _ = (∑ n∈range m,f n*x^n)+(f m+x*H (m+1))*x^m := by
          rw [sum_range_succ,pow_succ]
          ring
        _ = _ := by rw [← step m,ih]
  let M := J.sup id+1
  have sub : J⊆range M := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  have rest : 0≤H M*x^M := mul_nonneg
    (div_nonneg (add_nonneg (f0 _) (mul_nonneg x0 (f0 _))) dpos.le) (pow_nonneg x0 _)
  exact (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => mul_nonneg (f0 n) (pow_nonneg x0 n))).trans
    (by have := telescope M; change _ ≤ H 0; linarith)

private theorem unit_res {v : ℕ} (h : v%3≠0) : v%3=1 ∨ v%3=2 := by omega

private theorem weight_mul {p v : ℕ} (hp : p%3≠0) (hv : v%3≠0) (A B : ℚ) :
    weight A B (p*v) = if p%3=1 then weight A B v else weight B A v := by
  unfold weight
  rw [Nat.mul_mod]
  rcases unit_res hp with h|h <;> rcases unit_res hv with g|g <;> simp [h,g]

private theorem square_period {p v : ℕ} (hp : p%3≠0) (A B : ℚ) (n : ℕ) :
    weight A B (p^(n+2)*v) = weight A B (p^n*v) := by
  have square : (p*p)%3=1 := by
    rw [Nat.mul_mod]
    rcases unit_res hp with h|h <;> simp [h]
  have phase : (p^(n+2)*v)%3=(p^n*v)%3 := by
    rw [show p^(n+2)*v=(p^n*v)*(p*p) by ring, Nat.mul_mod,square]
    simp
  simp only [weight,phase]

private theorem fiber {p v : ℕ} (hp : 2≤p) (p3 : p%3≠0) (v3 : v%3≠0)
    (A B : ℚ) (ha : 0≤A) (hb : 0≤B) (F : Finset ℕ) (j : ℕ→ℕ)
    (shape : ∀ u∈F,u=p^(j u)*v) :
    ∑ u∈F,weight A B u/(u:ℚ) ≤ weight (liftWeight p A B) (liftWeight p B A) v/(v:ℚ) := by
  let x := 1/(p:ℚ)
  let f (k : ℕ) := weight A B (p^k*v)
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have x0 : 0≤x := by dsimp [x]; positivity
  have x1 : x<1 := (div_lt_one (by linarith : (0:ℚ)<p)).mpr pp
  have inj : ∀ i∈F,∀ k∈F,j i=j k → i=k := by
    intro i hi k hk eq
    exact (shape i hi).trans (by simpa only [eq] using (shape k hk).symm)
  have h := periodic_sum x x0 x1 f (fun n => by dsimp only [f,weight]; split <;> assumption)
    (square_period p3 A B) (F.image j)
  have first : (f 0+x*f 1)/(1-x^2)=weight (liftWeight p A B) (liftWeight p B A) v := by
    simp only [f,pow_zero,pow_one,one_mul, weight_mul p3 v3]
    by_cases g : p%3=1 <;> by_cases t : v%3=1 <;> simp [weight,liftWeight,x,g,t]
  calc
    _ = (∑ n∈F.image j,f n*x^n)*(1/(v:ℚ)) := by
      rw [sum_image inj,sum_mul]
      apply sum_congr rfl
      intro u hu
      calc
        _ = weight A B (p^(j u)*v)/((p^(j u)*v : ℕ):ℚ) :=
          congrArg (fun t : ℕ => weight A B t/(t:ℚ)) (shape u hu)
        _ = _ := by simp only [f,x,Nat.cast_mul,Nat.cast_pow,
          div_eq_mul_inv,mul_inv_rev,one_mul]; ring
    _ ≤ _ := by
      rw [← first]
      simpa only [div_eq_mul_inv,one_mul] using
          mul_le_mul_of_nonneg_right h (show 0≤1/(v:ℚ) by positivity)

private theorem lift_nonneg {p : ℕ} (hp : 2≤p) {A B : ℚ} (ha : 0≤A) (hb : 0≤B) :
    0≤liftWeight p A B := by
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have x0 : (0:ℚ)≤1/p := by positivity
  have x1 : (1:ℚ)/p<1 := (div_lt_one (by linarith : (0:ℚ)<p)).mpr pp
  have dpos : 0<1-(1/(p:ℚ))^2 := by
    nlinarith [mul_pos (sub_pos.mpr x1) (show 0<(1:ℚ)+1/p by linarith)]
  exact div_nonneg (add_nonneg ha (mul_nonneg x0 (by split <;> assumption))) dpos.le

private theorem lift_diagonal {p : ℕ} (hp : 2≤p) (p3 : p%3≠0) (A B : ℚ) :
    liftWeight p A B+liftWeight p B A=(A+B)*((p:ℚ)/((p:ℚ)-1)) ∧
    liftWeight p A B-liftWeight p B A=(A-B)*((p:ℚ)/((p:ℚ)-chi3 p)) := by
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have p0 : (p:ℚ)≠0 := by linarith
  have pm : (p:ℚ)-1≠0 := by linarith
  have pp' : (p:ℚ)+1≠0 := by linarith
  have x1 : (1:ℚ)/p<1 := (div_lt_one (by linarith : (0:ℚ)<p)).mpr pp
  have dn : 1-(1/(p:ℚ))^2≠0 := ne_of_gt (by
    nlinarith [mul_pos (sub_pos.mpr x1) (show 0<(1:ℚ)+1/p by positivity)])
  have sqnz : -1+(p:ℚ)^2 ≠ 0 := by
    nlinarith [mul_pos (sub_pos.mpr pp) (show 0<(p:ℚ)+1 by linarith)]
  rcases unit_res p3 with r|r <;> norm_num [liftWeight,chi3,r] <;>
    constructor <;> field_simp [p0,pm,pp',dn] <;> ring_nf <;> field_simp [sqnz] <;> ring

private def Supported (S : Finset ℕ) (n : ℕ) : Prop :=
  n≠0 ∧ ∀ p : ℕ,p.Prime → p∣n → p∈S

/-- The exact Euler-product majorant for a finite subset of the positive S-smooth
numbers. A and B respectively weight the residues one and two modulo three. -/
theorem smooth_bound (S U : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ p≠3)
    (hU : ∀ u∈U,u≠0 ∧ ∀ p : ℕ,p.Prime → p∣u → p∈S)
    (A B : ℚ) (ha : 0≤A) (hb : 0≤B) :
    ∑ u∈U,weight A B u/(u:ℚ) ≤
      (A+B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-1)) +
      (A-B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-chi3 p)) := by
  change ∀ u∈U,Supported S u at hU
  induction S using Finset.induction_on generalizing U A B with
  | empty =>
    have sub : U ⊆ {1} := by
      intro u hu
      by_contra hn
      have ne : u≠1 := fun eq => hn (mem_singleton.mpr eq)
      exact notMem_empty _ ((hU u hu).2 _ (Nat.minFac_prime ne) (Nat.minFac_dvd u))
    calc
      _ ≤ ∑ u∈({1}:Finset ℕ),weight A B u/(u:ℚ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => div_nonneg (by unfold weight; split <;> assumption) (Nat.cast_nonneg _))
      _ = _ := by simp [weight]; ring
  | @insert p S np ih =>
    have prime := (hS p (mem_insert_self ..)).1
    have p3 : p%3≠0 := fun e => (hS p (mem_insert_self ..)).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero e)).symm
    have primes (r) (hr : r∈S) := hS r (mem_insert_of_mem hr)
    let v (u : ℕ) := u / p^u.factorization p
    let j (u : ℕ) := u.factorization p
    let V := U.image v
    have smooth (w) (hw : w∈V) : Supported S w := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      have h := hU u hu
      exact ⟨(Nat.ordCompl_pos p h.1).ne',fun r pr hr => by
        rcases mem_insert.mp (h.2 r pr (hr.trans (Nat.ordCompl_dvd u p))) with eq|member
        · subst r
          exact False.elim ((Nat.not_dvd_ordCompl prime h.1) hr)
        · exact member⟩
    have strip (w) (hw : w∈V) :
        ∑ u∈U.filter (fun u => v u=w),weight A B u/(u:ℚ) ≤
          weight (liftWeight p A B) (liftWeight p B A) w/(w:ℚ) := by
      have w3 : w%3≠0 := fun e =>
        (primes 3 ((smooth w hw).2 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero e))).2 rfl
      apply fiber prime.two_le p3 w3 A B ha hb _ j
      intro u hu
      have e : u=p^(j u)*v u := (Nat.ordProj_mul_ordCompl_eq_self u p).symm
      rw [(mem_filter.mp hu).2] at e
      exact e
    rw [← sum_fiberwise_of_maps_to (g:=v) (t:=V) (fun u hu => mem_image_of_mem _ hu)]
    refine (sum_le_sum strip).trans ?_
    refine (ih V primes _ _ (lift_nonneg prime.two_le ha hb) (lift_nonneg prime.two_le hb ha) smooth).trans (le_of_eq ?_)
    obtain ⟨addw,subw⟩ := lift_diagonal prime.two_le p3 A B
    rw [addw,subw,prod_insert np,prod_insert np]
    ring

/-- Omitting the unit removes its full residue-one weight from the bound. -/
theorem nontrivial_bound (S U : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ p≠3)
    (hU : ∀ u∈U,u≠0 ∧ ∀ p : ℕ,p.Prime → p∣u → p∈S) (one : 1∉U)
    (A B : ℚ) (ha : 0≤A) (hb : 0≤B) :
    ∑ u∈U,weight A B u/(u:ℚ) ≤
      (A+B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-1)) +
      (A-B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-chi3 p)) - A := by
  have h := smooth_bound S (insert 1 U) hS (fun u hu => by
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨one_ne_zero,fun p pr d => ((not_le_of_gt pr.one_lt) (Nat.le_of_dvd one_pos d)).elim⟩
    · exact hU u h) A B ha hb
  rw [sum_insert one] at h
  simp only [Nat.cast_one,div_one,show weight A B 1=A by norm_num [weight]] at h
  linarith

end ThinSignedEuler

namespace ThinLeafComplement

open Finset

/-- The odd part of the successor of a leaf. -/
def oddPart (q : ℕ) : ℕ := (q+1)/2^(q+1).factorization 2

/-- The signed Euler loss bound for simple leaves whose odd parts have support in S. -/
def lossBound (S : Finset ℕ) : ℚ :=
  (∏ p∈S,(p:ℚ)/((p:ℚ)-1)) +
    (1/3:ℚ)*(∏ p∈S,(p:ℚ)/((p:ℚ)-ThinSignedEuler.chi3 p)) - 4/3

theorem signed_mass (S L : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ p≠3)
    (leaves : ∀ q∈L, 2∣q+1 ∧ q%3=1 ∧ 1<oddPart q ∧
      ∀ r : ℕ, r.Prime → r∣oddPart q → r∈S) :
    ∑ q∈L,2/((q:ℚ)+1) ≤ lossBound S := by
  let k (q : ℕ) := (q+1).factorization 2
  have spec (q) (hq : q∈L) : 0<oddPart q ∧ 0<k q ∧ q%3=1 ∧ q+1=2^(k q)*oddPart q :=
    ⟨by have := (leaves q hq).2.2.1; omega,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (leaves q hq).1,
      (leaves q hq).2.1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have smooth (d) (hd : d∈L.image oddPart) : d≠0 ∧ ∀ r : ℕ,r.Prime → r∣d → r∈S := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact ⟨(spec q hq).1.ne',(leaves q hq).2.2.2⟩
  have ne : 1∉L.image oddPart := by
    intro h
    obtain ⟨q,hq,eq⟩ := mem_image.mp h
    have := (leaves q hq).2.2.1
    omega
  have hb := ThinSignedEuler.nontrivial_bound S (L.image oddPart) hS smooth ne
    (4/3) (2/3) (by norm_num) (by norm_num)
  refine (ThinDonorParity.split_mass L oddPart k spec).trans ?_
  calc
    _ = ∑ d∈L.image oddPart,ThinSignedEuler.weight (4/3) (2/3) d/(d:ℚ) := by
      simp only [ThinSignedEuler.weight,div_eq_mul_inv,one_mul]
    _ ≤ _ := by
      simpa only [lossBound,show ((4/3+2/3)/2:ℚ)=1 by norm_num,
        show ((4/3-2/3)/2:ℚ)=1/3 by norm_num,one_mul] using hb

end ThinLeafComplement

namespace TerminalSmooth

open Finset

theorem bonferroni (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 - f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have h := hf p (mem_insert_self ..)
    have hs (q) (hq : q ∈ S) := hf q (mem_insert_of_mem hq)
    have total := sum_nonneg (fun q hq => (hs q hq).1)
    have step := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h.2)
    rw [sum_insert hp,prod_insert hp]
    nlinarith [mul_nonneg h.1 total]

theorem prod_bound_by_sum {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i∈F, 0≤x i) {C : ℚ} (hC : ∑ i∈F,x i ≤ C) (hlt : C<1) :
    ∏ i∈F,(1+x i) ≤ 1/(1-C) := by
  classical
  have main : ∀ G : Finset ι, G ⊆ F → (1-∑ i∈G,x i)*(∏ i∈G,(1+x i)) ≤ 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | @insert t G ht ih =>
      intro hg
      have g : G ⊆ F := (Finset.subset_insert _ _).trans hg
      have v := hx t (hg (Finset.mem_insert_self ..))
      have s : 0≤ ∑ i∈G,x i := Finset.sum_nonneg fun i hi => hx i (g hi)
      have pos : 0 ≤ ∏ i∈G,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1-(x t+∑ i∈G,x i))*(1+x t) ≤ 1-∑ i∈G,x i := by nlinarith [mul_nonneg v s,sq_nonneg (x t)]
      rw [Finset.sum_insert ht,Finset.prod_insert ht,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0≤∏ i∈F,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0<1-C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))

end TerminalSmooth

namespace TerminalSmooth

open Finset

theorem reciprocal_path_product (L : Finset ℕ) (two : ∀ q∈L, 2≤q) {D : ℚ}
    (hD : D<1) (mass : ∑ q∈L, 2/((q:ℚ)+1) ≤ D) :
    ∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1/(1-D) := by
  let w (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
  have pos (q : ℕ) (hq : q∈L) : (2:ℚ)≤q := by exact_mod_cast two q hq
  have hW : 0≤∏ q∈L,w q := prod_nonneg fun q hq => div_nonneg (by positivity) (by linarith [pos q hq])
  have lower := bonferroni L (fun q => 2/((q:ℚ)+1)) (fun q hq => ⟨by positivity,by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [pos q hq]⟩)
  have exactProd : (∏ q∈L,w q)*(∏ q∈L,(1-2/((q:ℚ)+1)))=1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro q hq
    have h := pos q hq
    dsimp only [w]
    field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
    ring
  change (∏ q∈L,w q) ≤ _
  apply (le_div_iff₀ (by linarith)).mpr
  exact (mul_le_mul_of_nonneg_left ((sub_le_sub_left mass 1).trans lower) hW).trans_eq exactProd

end TerminalSmooth

namespace HalfSparse

open Finset

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3 (shifts_two_mod_three)

/-- The binary seed accounts for 3. Every other simple prime is 1 modulo 3,
and every odd prime dividing a terminal shift divides the fixed core. -/
theorem ordinary_inputs {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hmod : a % 4 = 3) (ordinary : ∀ z ∈ c.primeFactors, z % 3 = 1)
    (primes : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    3 ∈ S ∧ ¬3 ∣ c ∧ (∀ p ∈ S.erase 3, p%3=1) ∧
      (∀ t ∈ S.erase 3, (∀ q ∈ S.erase 3, ¬q ∣ t+1) →
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t+1 → r ∣ c) := by
  let V := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
  rw [sigma_power_two_times (by omega) hc] at balance
  have norm : (2^a+1)*V*(∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S,p) := by
    simpa only [V,pow_succ,Nat.add_comm,mul_assoc,mul_left_comm,mul_comm] using balance
  have primeS := fun p (hp : p ∈ S) => (primes p hp).1
  have route {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
      (hd : r ∣ 2^(a+1)*c*(∏ p ∈ S,p)) : r ∣ c ∨ r ∈ S := by
    rcases rp.dvd_mul.mp hd with left | right
    · exact Or.inl ((rp.dvd_mul.mp left).resolve_left (fun df =>
        r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow df))))
    · obtain ⟨p, hp, dp⟩ := (rp.prime.dvd_finsetProd_iff _).mp right
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq rp (primeS p hp)).mp dp) ▸ hp)
  have no3 : ¬3 ∣ c := by
    intro hd
    have bad := ordinary 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hc.pos.ne'⟩)
    norm_num at bad
  have oddA : Odd a := Nat.odd_iff.mpr (by omega)
  have seed : 3 ∣ 2^a+1 := by simpa using oddA.nat_add_dvd_pow_add_pow 2 1
  have three : 3 ∈ S := by
    apply Or.resolve_left (route Nat.prime_three (by decide) ?_) no3
    rw [←norm]
    exact (seed.mul_right V).mul_right _
  have bound := shifts_two_mod_three oddA hc.pos.ne' primeS norm
  rw [Nat.factorization_eq_zero_of_not_dvd no3] at bound
  have empty : S.filter (fun p => p%3=2) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp bound)
  have residues (p : ℕ) (hp : p ∈ S.erase 3) : p%3=1 := by
    obtain ⟨ne,hs⟩ := mem_erase.mp hp
    have nz : ¬3 ∣ p := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (primeS p hs)).mp d).symm
    have n2 : p%3 ≠ 2 := fun e => Finset.notMem_empty p (empty ▸ mem_filter.mpr ⟨hs,e⟩)
    omega
  refine ⟨three,no3,residues,?_⟩
  intro t ht terminal r rp r2 rd
  have routed : r ∣ c ∨ r ∈ S := by
    apply route rp r2
    rw [←norm]
    exact (rd.trans (dvd_prod_of_mem (fun p : ℕ => p+1) (mem_erase.mp ht).2)).mul_left _
  apply routed.resolve_right
  intro rs
  have r3 : r ≠ 3 := by
    rintro rfl
    have := residues t ht
    omega
  exact terminal r (mem_erase.mpr ⟨r3,rs⟩) rd

end HalfSparse

namespace HalfSparse

open Finset

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3 (odd_seed_residue)

private theorem factor_not_one {x m : ℕ} (hx : x ≠ 0) (hm : 1 < m) (bad : x%m≠1) :
    ∃ p : ℕ, p.Prime ∧ p∣x ∧ p%m≠1 := by
  by_contra! allOne
  apply bad
  have same (l : List ℕ) (each : ∀p∈l,p%m=1) : l.prod%m=1 := by
    induction l with
    | nil => exact Nat.mod_eq_of_lt hm
    | cons p l ih =>
      rw [List.prod_cons,Nat.mul_mod,each p (by simp),ih (fun q hq => each q (by simp [hq]))]
      simp [Nat.mod_eq_of_lt hm]
  rw [←Nat.prod_primeFactorsList hx]
  exact same _ (fun p hp => allOne p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp))

private theorem right_factor {a c r : ℕ} {T : Finset ℕ} (rp : r.Prime) (r2 : r≠2)
    (pr : ∀p∈T,p.Prime) (d : r∣2^(a+1)*c*(∏p∈T,p)) : r∣c ∨ r∈T := by
  rcases rp.dvd_mul.mp d with d|d
  · exact Or.inl ((rp.dvd_mul.mp d).resolve_left fun u =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow u)))
  · obtain ⟨p,hp,div⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq rp (pr p hp)).mp div) ▸ hp)

private theorem nine_of_nineteen (a : ℕ) (hit : 19 ∣ 2^a+1) : 9 ∣ 2^a+1 := by
  have period (m : ℕ) (hm : 1 < m) (per : (2:ℕ)^18%m=1) :
      (2^a+1)%m = (2^(a%18)+1)%m := by
    apply Nat.ModEq.add_right 1
    have exp := (Nat.mod_add_div a 18).symm
    calc (2^a)%m = (2^(a%18)*(2^18)^(a/18))%m := by
           conv_lhs => rw [exp,pow_add,pow_mul]
         _ = (2^(a%18))%m := by
           have one : ((2^18)^(a/18))%m=1 := by
             rw [Nat.pow_mod,per,one_pow,Nat.mod_eq_of_lt hm]
           rw [Nat.mul_mod,one,mul_one,Nat.mod_mod]
  have tab : ∀ i : Fin 18, (2^i.val+1)%19=0 → (2^i.val+1)%9=0 := by decide
  have h19 := Nat.mod_eq_zero_of_dvd hit
  rw [period 19 (by decide) (by decide)] at h19
  apply Nat.dvd_of_mod_eq_zero
  rw [period 9 (by decide) (by decide)]
  exact tab ⟨a%18,Nat.mod_lt _ (by decide)⟩ h19

/-- Some prime from the ordinary core divides the binary seed, is 19 modulo
24, and is different from 19. -/
theorem ordinary_seed {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hmod : a%4=3) (ordinary : ∀z∈c.primeFactors,z%3=1)
    (primes : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (balance : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p)) *
      (∏p∈S,(1+p)) = (2*(2^a*c))*(∏p∈S,p)) :
    ∃ z ∈ c.primeFactors, z%24=19 ∧ z∣2^a+1 ∧ z≠19 := by
  obtain ⟨hs3,no3,residues,_⟩ := ordinary_inputs hc ha hmod ordinary primes balance
  let V := ∏w∈c.primeFactors,(1+w^c.factorization w)
  rw [sigma_power_two_times (by omega) hc] at balance
  have norm : (2^a+1)*V*(∏p∈S,(p+1)) = 2^(a+1)*c*(∏p∈S,p) := by
    simpa only [V,pow_succ,Nat.add_comm,mul_assoc,mul_left_comm,mul_comm] using balance
  have pr := fun p (hp : p∈S) => (primes p hp).1
  have oddA : Odd a := Nat.odd_iff.mpr (by omega)
  have source {r : ℕ} (rp : r.Prime) (r2 : r≠2)
      (d : r ∣ (2^a+1)*V*(∏p∈S,(p+1))) : r∣c ∨ r∈S :=
    right_factor rp r2 pr (norm ▸ d)
  have no9 : ¬9 ∣ 2^a+1 := by
    intro d
    have both : 3*3 ∣ 2^(a+1)*c*(∏p∈S,p) := norm ▸ (d.mul_right V).mul_right _
    rw [←mul_prod_erase S (fun p : ℕ => p) hs3] at both
    have rem : 3 ∣ 2^(a+1)*c*(∏p∈S.erase 3,p) := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
      simpa only [mul_comm,mul_left_comm,mul_assoc] using both
    rcases right_factor Nat.prime_three (by decide) (fun p hp => pr p (mem_erase.mp hp).2) rem with h|h
    · exact no3 h
    · exact (mem_erase.mp h).1 rfl
  have simple {p : ℕ} (ps : p∈S.erase 3) (p8 : p%8=3) : False := by
    have p3 := residues p ps
    obtain ⟨r,rp,rd,rm⟩ := factor_not_one (x:=(p+1)/4) (m:=3) (by omega) (by decide) (by omega)
    have r2 : r≠2 := by rintro rfl; omega
    have r3 : r≠3 := by rintro rfl; omega
    have edge := rd.trans (Nat.div_dvd_of_dvd (by omega : 4∣p+1))
    rcases source rp r2 ((edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) (mem_erase.mp ps).2)).mul_left _) with dc|rs
    · exact rm (ordinary r (Nat.mem_primeFactors.mpr ⟨rp,dc,hc.pos.ne'⟩))
    · exact rm (residues r (mem_erase.mpr ⟨r3,rs⟩))
  have seed : 3∣2^a+1 := by simpa using oddA.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m,form⟩ := seed
  have e8 : 8 ∣ 2^a := pow_dvd_pow 2 (by omega : 3≤a)
  have m8 : m%8=3 := by omega
  obtain ⟨p,pp,pd,not1⟩ := factor_not_one (x:=m) (m:=8) (by omega) (by decide) (by omega)
  have pseed : p∣2^a+1 := form ▸ dvd_mul_of_dvd_right pd 3
  have p2 : p≠2 := by rintro rfl; omega
  have p3 : p≠3 := by
    rintro rfl
    apply no9
    rw [form]
    exact Nat.mul_dvd_mul_left 3 pd
  have p8 := (odd_seed_residue pp p2 oddA pseed).resolve_left not1
  have core := (source pp p2 ((pseed.mul_right V).mul_right _)).resolve_right
    (fun ps => simple (mem_erase.mpr ⟨p3,ps⟩) p8)
  have pc := Nat.mem_primeFactors.mpr ⟨pp,core,hc.pos.ne'⟩
  have pm := ordinary p pc
  exact ⟨p,pc,by omega,pseed,fun eq => no9 (nine_of_nineteen a (eq ▸ pseed))⟩

end HalfSparse

namespace SparseForest

open Finset

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)

open SparsePathBase (B_step one_add_le_B path_bound)

open SparseSeedBase (source_budget seed_source_exclusive source_parent_unique)

def terminals (S : Finset ℕ) := (S.erase 3).filter (fun t => ∀ r ∈ S, ¬r ∣ 1+t)

private theorem ratio_product (F : Finset ℕ) (f : ℕ → ℚ) (nz : ∀ p∈F, f p ≠ 0) :
    (∏ p∈F, (1+1/f p)) * (∏ p∈F, f p) = ∏ p∈F, (1+f p) := by
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [add_mul,one_mul,div_mul_cancel₀ _ (nz p hp),add_comm]

/-- Exact normalized balance after removing the simple prime 3. -/
theorem normalized {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (hs : 3∈S)
    (primes : ∀ p∈S, p.Prime)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S, (1+p)) = (2*(2^a*c)) * (∏ p∈S, p)) :
    (2:ℚ) = (1+1/(2:ℚ)^a) * (∏ r∈c.primeFactors, (1+1/(r:ℚ)^c.factorization r)) *
      (4/3) * (∏ p∈S.erase 3, (1+1/(p:ℚ))) := by
  rw [sigma_power_two_times ha hc] at bal
  have E : ((2:ℚ)^a+1)*(∏r∈c.primeFactors, (1+(r:ℚ)^c.factorization r))*
      (∏p∈S, (1+(p:ℚ))) = (2*((2:ℚ)^a*c))*(∏p∈S, (p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x:ℚ)) bal
  have coreDen : (∏r∈c.primeFactors, (r:ℚ)^c.factorization r) = c := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hc.pos.ne')
  have core := ratio_product c.primeFactors (fun r => (r:ℚ)^c.factorization r)
    (fun r hr => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hr).ne_zero))
  rw [coreDen] at core
  have simple := ratio_product S (fun r => (r:ℚ))
    (fun r hr => Nat.cast_ne_zero.mpr (primes r hr).ne_zero)
  have two : (1+1/(2:ℚ)^a)*(2:ℚ)^a=(2:ℚ)^a+1 := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  have nz : (2:ℚ)^a*c*(∏p∈S, (p:ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hc.pos.ne'))
      (prod_ne_zero_iff.mpr (fun p hp => Nat.cast_ne_zero.mpr (primes p hp).ne_zero))
  have full : (1+1/(2:ℚ)^a)*(∏r∈c.primeFactors, (1+1/(r:ℚ)^c.factorization r))*
      (∏p∈S, (1+1/(p:ℚ))) = 2 := by
    apply mul_right_cancel₀ nz
    calc
      _ = ((1+1/(2:ℚ)^a)*(2:ℚ)^a) *
          ((∏r∈c.primeFactors, (1+1/(r:ℚ)^c.factorization r))*(c:ℚ)) *
          ((∏p∈S, (1+1/(p:ℚ)))*(∏p∈S, (p:ℚ))) := by ring
      _ = (2*((2:ℚ)^a*c))*(∏p∈S, (p:ℚ)) := by rw [two,core,simple]; exact E
      _ = _ := by ring
  rw [←mul_prod_erase S (fun p => 1+1/(p:ℚ)) hs] at full
  norm_num only [Nat.cast_ofNat,show 1+(1:ℚ)/3=4/3 by norm_num] at full
  simpa only [mul_assoc] using full.symm

/-- The factors for any finite set of odd simple primes are bounded by the
weights of its true outgoing-leaves when each odd child has a unique parent. -/
theorem envelope (H : Finset ℕ) (pr : ∀p∈H, p.Prime ∧ p≠2)
    (unique : ∀r∈H, ∀p∈H, ∀q∈H, r∣1+p → r∣1+q → p=q) :
    (∏p∈H, (1+1/(p:ℚ))) ≤
      ∏q∈H.filter (fun q => ∀r∈H, ¬r∣1+q), ((q:ℚ)+1)/((q:ℚ)-1) := by
  classical
  let has (p : ℕ) := ∃r∈H, r∣1+p
  let g (p : ℕ) := if e : has p then e.choose else 0
  have nonzero : 0∉H := fun h => Nat.not_prime_zero (pr 0 h).1
  have mem (p : ℕ) : g p∈H ↔ has p := by
    by_cases e : has p
    · exact ⟨fun _ => e,fun _ => by simpa only [g,dif_pos e] using e.choose_spec.1⟩
    · simpa only [g,dif_neg e] using (iff_of_false nonzero e : 0∈H ↔ has p)
  have edge (p : ℕ) (hg : g p∈H) : g p∣1+p := by
    have e := (mem p).mp hg
    simpa only [g,dif_pos e] using e.choose_spec.2
  have pair (p : ℕ) (hp : p∈H) (hg : g p∈H) : 2*g p ≤ p+1 := by
    obtain ⟨k,hk⟩ := edge p hg
    have oddp := Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2)
    have oddg := Nat.odd_iff.mp ((pr _ hg).1.odd_of_ne_two (pr _ hg).2)
    have two : 2≤k := by
      by_contra! small
      interval_cases k
      · simp_all
      · simp_all
        omega
    simpa only [mul_comm 2 (g p),←hk,Nat.add_comm 1 p] using Nat.mul_le_mul_left (g p) two
  have desc (p : ℕ) (hp : p∈H) (hg : g p∈H) : g p<p := by
    have := (pr _ hg).1.two_le
    have := pair p hp hg
    omega
  have only (p : ℕ) (hp : p∈H) (q : ℕ) (hq : q∈H) (hg : g p∈H) (eq : g p=g q) : p=q :=
    unique _ hg p hp q hq (edge p hg) (eq ▸ edge q (eq ▸ hg))
  have fold := path_bound g (fun q => ((q:ℚ)+1)/((q:ℚ)-1)) H.card H rfl
    (fun p hp => (pr p hp).1.pos) desc only (fun p hp => one_add_le_B (pr p hp).1.two_le)
    (fun p hp hg => B_step (pr _ hg).1.two_le (pair p hp hg))
  have same : H.filter (fun q => g q∉H) = H.filter (fun q => ∀r∈H, ¬r∣1+q) := by
    apply filter_congr
    intro p _
    rw [mem]
    simp only [has,not_exists,not_and]
  rw [←same]
  exact fold

/-- For an odd exponent with the simple prime 3 present, erasing 3 preserves
all outgoing terminals of every other vertex in the full simple-prime set. -/
theorem terminal_bound {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c) (three : 3∈S)
    (pr : ∀p∈S, p.Prime ∧ ¬ p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S, (1+p)) = (2*(2^a*c)) * (∏ p∈S, p)) :
    (∏p∈S.erase 3, (1+1/(p:ℚ))) ≤ ∏q∈terminals S, ((q:ℚ)+1)/((q:ℚ)-1) := by
  let K := ∏ p∈c.primeFactors, (1+p^c.factorization p)
  have hK : K≠0 := prod_ne_zero_iff.mpr (fun _ _ => by omega)
  rw [sigma_power_two_times ha.pos hc] at bal
  have oddpr (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 := by
    refine ⟨(pr p hp).1,?_⟩
    rintro rfl
    exact (pr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.pos.ne') c)
  have one (r : ℕ) (hr : r∈S) : (∑x∈S, (1+x).factorization r) ≤ 1 := by
    have := source_budget ha.pos hc.pos.ne' hK hr pr bal
    omega
  have seed : 3∣2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have absent := (seed_source_exclusive ha.pos hc.pos.ne' hK three pr bal seed).2.2
  have fold := envelope (S.erase 3) (fun p hp => oddpr p (mem_of_mem_erase hp))
    (fun r hr _ hp _ hq h1 h2 => source_parent_unique (one r (mem_of_mem_erase hr))
      (pr r (mem_of_mem_erase hr)).1 (mem_of_mem_erase hp) (mem_of_mem_erase hq) h1 h2)
  have same : (S.erase 3).filter (fun x => ∀r∈S.erase 3, ¬r∣1+x) = terminals S := by
    apply filter_congr
    intro x hx
    constructor
    · intro h r hr
      by_cases hr3 : r=3
      · exact hr3 ▸ absent x (mem_of_mem_erase hx)
      · exact h r (mem_erase.mpr ⟨hr3,hr⟩)
    · intro h r hr
      exact h r (mem_of_mem_erase hr)
  rwa [same] at fold

end SparseForest

namespace SparseSharp

open Finset

open ThinLeafComplement

theorem core_bounds (C : Finset ℕ) (e : ℕ → ℕ)
    (primes : ∀ r∈C, r.Prime) (ordinary : ∀ r∈C, r%3=1)
    (rep : ∀ r∈C, 2≤e r) (sparse : ∑ r∈C, 1/(r:ℚ) ≤ 1/39) :
    lossBound C ≤ 2/57 ∧ ∏ r∈C,(1+1/(r:ℚ)^(e r)) ≤ 1521/1520 := by
  let P := ∏ r∈C,(r:ℚ)/((r:ℚ)-1)
  have two (r) (hr : r∈C) : (2:ℚ)≤r := by exact_mod_cast (primes r hr).two_le
  have single (r) (hr : r∈C) : 1/(r:ℚ) ≤ 1/39 :=
    (single_le_sum (f:=fun i : ℕ => 1/(i:ℚ)) (fun i _ => by positivity) hr).trans sparse
  have large (r) (hr : r∈C) : (39:ℚ)≤r := by
    have h := (div_le_iff₀ (by linarith [two r hr] : (0:ℚ)<r)).mp (single r hr)
    linarith
  have lower := TerminalSmooth.bonferroni C (fun r => 1/(r:ℚ))
    (fun r hr => ⟨by positivity,(single r hr).trans (by norm_num)⟩)
  have exactP : P*(∏ r∈C, (1-1/(r:ℚ)))=1 := by
    dsimp only [P]
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro r hr
    have h := two r hr
    field_simp [show (r:ℚ)≠0 by linarith,show (r:ℚ)-1≠0 by linarith]
  have p0 : 0≤P := prod_nonneg fun r hr => div_nonneg (by positivity) (by linarith [two r hr])
  have ub : P ≤ 39/38 := by
    have m := mul_le_mul_of_nonneg_left
      ((sub_le_sub_left sparse 1).trans lower) p0
    linarith
  have peq : (∏ r∈C,(r:ℚ)/((r:ℚ)-ThinSignedEuler.chi3 r))=P := by
    apply prod_congr rfl
    intro r hr
    simp [ThinSignedEuler.chi3,ordinary r hr]
  constructor
  · change P+(1/3:ℚ)*_ -4/3 ≤ _
    rw [peq]
    linarith
  · have smallPower (r) (hr : r∈C) : 1/(r:ℚ)^(e r) ≤ (1/(r:ℚ))/39 := by
      have hi := large r hr
      have square := pow_le_pow_right₀ (by linarith : (1:ℚ)≤r) (rep r hr)
      have d : (r:ℚ)*39 ≤ (r:ℚ)^e r :=
        (by nlinarith [mul_nonneg (by positivity : 0≤(r:ℚ)) (sub_nonneg.mpr hi)] :
          (r:ℚ)*39 ≤ (r:ℚ)^2).trans square
      rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) (by norm_num)) d
    have lim : ∑ r∈C,1/(r:ℚ)^e r ≤ 1/1521 := by
      refine (sum_le_sum smallPower).trans ?_
      rw [← Finset.sum_div]
      linarith
    exact (TerminalSmooth.prod_bound_by_sum C _ (fun _ _ => by positivity)
      lim (by norm_num)).trans (by norm_num)

theorem mersenne_bound (M : Finset ℕ) (pr : ∀ q∈M,q.Prime)
    (ord : ∀ q∈M,q%3=1) (power : ∀ q∈M, ∃ k : ℕ, q+1=2^k) :
    ∏ q∈M,(((q:ℚ)+1)/((q:ℚ)-1)) ≤ (4/3)*(16/15)*(64/63)*(2048/2047) := by
  let w (q : ℕ) := if q=3 then (1:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)
  have ne (q) (h : q∈M) : q≠3 := by have := ord q h; omega
  have result := SparsePathBase.mersenne_bound w M pr power (by
    intro q hq
    have lo : (2:ℚ)≤q := by exact_mod_cast (pr q hq).two_le
    dsimp only [w]
    rw [if_neg (ne q hq)]
    exact ⟨div_pos (by positivity) (by linarith),le_rfl⟩) (by norm_num [w])
  have eq : (∏q∈M,w q) = ∏q∈M,(((q:ℚ)+1)/((q:ℚ)-1)) :=
    prod_congr rfl (fun q hq => if_neg (ne q hq))
  rw [eq] at result
  exact result.trans (by norm_num [w])

theorem terminal_bound (C T : Finset ℕ)
    (primes : ∀ r∈C, r.Prime ∧ r≠3)
    (tp : ∀ q∈T,q.Prime)
    (loss : lossBound C ≤ 2/57)
    (data_ : ∀ q∈T, 2≤q ∧ 2∣q+1 ∧ q%3=1 ∧
      ∀ r : ℕ,r.Prime → r∣oddPart q → r∈C) :
    ∏ q∈T,(((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((4/3)*(16/15)*(64/63)*(2048/2047))*(57/55) := by
  let M := T.filter (fun q => oddPart q=1)
  let L := T.filter (fun q => ¬ oddPart q=1)
  have mass := ThinLeafComplement.signed_mass C L primes (by
    intro q hq
    obtain ⟨mem,ne⟩ := mem_filter.mp hq
    obtain ⟨_,ev,ord,fac⟩ := data_ q mem
    have pos : 0<oddPart q := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    exact ⟨ev,ord,by omega,fac⟩)
  have lb := TerminalSmooth.reciprocal_path_product L
    (fun q h => (data_ q (mem_filter.mp h).1).1) (by norm_num : (2/57:ℚ)<1) (mass.trans loss)
  have mb := mersenne_bound M (fun q h => tp q (mem_filter.mp h).1)
    (fun q h => (data_ q (mem_filter.mp h).1).2.2.1) (by
      intro q h
      have eq := (mem_filter.mp h).2
      have prod := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
      change _*oddPart q=q+1 at prod
      rw [eq,mul_one] at prod
      exact ⟨_,prod.symm⟩)
  have l0 : 0≤∏ q∈L,(((q:ℚ)+1)/((q:ℚ)-1)) := by
    apply prod_nonneg
    intro q hq
    have t : (2:ℚ)≤q := by exact_mod_cast (data_ q (mem_filter.mp hq).1).1
    exact div_nonneg (by positivity) (by linarith)
  rw [← prod_filter_mul_prod_filter_not T (fun q => oddPart q=1)
    (fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1))]
  exact mul_le_mul mb (lb.trans (by norm_num)) l0 (by norm_num)

theorem impossible (C T : Finset ℕ) (a : ℕ) (e : ℕ → ℕ)
    (a11 : 11≤a) (primes : ∀ r∈C,r.Prime)
    (ordinary : ∀ r∈C,r%3=1) (rep : ∀ r∈C,2≤e r)
    (sparse : ∑ r∈C,1/(r:ℚ) ≤ 1/39)
    (tp : ∀ q∈T,q.Prime)
    (terminal : ∀ q∈T,2≤q ∧ 2∣q+1 ∧ q%3=1 ∧
      ∀ r : ℕ,r.Prime → r∣oddPart q → r∈C)
    (balance : (2:ℚ) ≤ (1+1/(2:ℚ)^a)*(∏r∈C,(1+1/(r:ℚ)^e r))*(4/3)*
      (∏q∈T,(((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have core := core_bounds C e primes ordinary rep sparse
  have leaves := terminal_bound C T (fun r hr => ⟨primes r hr,by have := ordinary r hr; omega⟩)
    tp core.1 terminal
  have binary : 1+1/(2:ℚ)^a ≤ 2049/2048 := by
    have h := one_div_le_one_div_of_le (by norm_num : 0<(2:ℚ)^11)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) a11)
    calc
      1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^11 := add_le_add_right h 1
      _ = _ := by norm_num
  have rep0 : 0≤∏r∈C,(1+1/(r:ℚ)^e r) := prod_nonneg fun _ _ => by positivity
  have l0 : 0≤∏q∈T,(((q:ℚ)+1)/((q:ℚ)-1)) := by
    apply prod_nonneg
    intro q hq
    have h : (2:ℚ)≤q := by exact_mod_cast (terminal q hq).1
    exact div_nonneg (by positivity) (by linarith)
  have f := mul_le_mul_of_nonneg_right (mul_le_mul binary core.2 rep0 (by norm_num))
    (by norm_num : (0:ℚ)≤4/3)
  have upper := mul_le_mul f leaves l0 (by norm_num)
  exact (not_lt_of_ge (balance.trans upper)) (by norm_num)

end SparseSharp

namespace SparseSharpConclusion

open Finset

theorem excludes (c : ℕ) (hc : Odd c) (rep : ∀ r∈c.primeFactors,2≤c.factorization r)
    (ordinary : ∀ r∈c.primeFactors,r%3=1) (sparse : (∑ r∈c.primeFactors,1/(r:ℚ))≤1/39)
    (a : ℕ) (S : Finset ℕ) (ha : 11≤a) (hm : a%4=3)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) :
    (∏ r∈(2^a*c).primeFactors,(1+r^(2^a*c).factorization r))*(∏ p∈S,(1+p)) ≠
      (2*(2^a*c))*(∏ p∈S,p) := by
  intro bal
  have oddA : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨three,_,residues,support⟩ := HalfSparse.ordinary_inputs hc (by omega) hm ordinary pr bal
  have norm := SparseForest.normalized (by omega : 0<a) hc three (fun p hp => (pr p hp).1) bal
  have paths := SparseForest.terminal_bound oddA hc three pr bal
  apply SparseSharp.impossible c.primeFactors (SparseForest.terminals S) a c.factorization
    ha (fun r hr => Nat.prime_of_mem_primeFactors hr) ordinary rep sparse
    (fun q hq => (pr q (mem_of_mem_erase (mem_filter.mp hq).1)).1)
  · intro q hq
    obtain ⟨he,term⟩ := mem_filter.mp hq
    have hS := mem_of_mem_erase he
    have qp := (pr q hS).1
    have q2 : q≠2 := by
      intro eq
      subst q
      exact (pr 2 hS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c)
    have even : 2∣q+1 := even_iff_two_dvd.mp (qp.odd_of_ne_two q2).add_one
    refine ⟨qp.two_le,even,residues q he,?_⟩
    intro r rp rd
    have n2 : r≠2 := by
      rintro rfl
      exact (Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)) rd
    have od : ThinLeafComplement.oddPart q ∣ q+1 := Nat.ordCompl_dvd (q+1) 2
    have core := support q he (fun t ht h => term t (mem_of_mem_erase ht) (by simpa [Nat.add_comm] using h))
      r rp n2 (rd.trans od)
    exact Nat.mem_primeFactors.mpr ⟨rp,core,hc.pos.ne'⟩
  · exact norm.le.trans (mul_le_mul_of_nonneg_left paths (by
      apply mul_nonneg _ (by norm_num)
      apply mul_nonneg (by positivity)
      exact prod_nonneg fun _ _ => by positivity))

end SparseSharpConclusion

namespace SharpChild

open Finset

private theorem of_mass_witness {C : Finset ℕ} {a : ℕ}
    (mass : (1:ℚ)/39 < ∑ r∈C, 1/(r:ℚ))
    (witness : ∃ z∈C, z%24=19 ∧ z∣2^a+1 ∧ z≠19) :
    2≤C.card ∧ (1:ℚ)/39 < (∑ r∈C, 1/(r:ℚ)) ∧
      ∃ z∈C, 43≤z ∧ z%24=19 ∧ z∣2^a+1 := by
  obtain ⟨z,hz,res,seed,ne⟩ := witness
  have large : 43≤z := by omega
  refine ⟨?_,mass,z,hz,large,res,seed⟩
  by_contra! small
  have only := Finset.card_le_one.mp (show C.card≤1 by omega)
  have sum_one : (∑r∈C, 1/(r:ℚ)) = 1/(z:ℚ) :=
    Finset.sum_eq_single_of_mem z hz (fun r hr nr => (nr (only r hr z hz)).elim)
  rw [sum_one] at mass
  have lower : (43:ℚ) ≤ z := by exact_mod_cast large
  have cap : 1/(z:ℚ) ≤ 1/43 := one_div_le_one_div_of_le (by norm_num) lower
  exact mass.not_ge (cap.trans (by norm_num))

/-- An ordinary powerful core in the registered balance needs two distinct
prime divisors, exceeds reciprocal mass 1/39, and contains a binary-seed
prime at least 43 congruent to 19 modulo 24. -/
theorem necessary (c : ℕ) (hc : Odd c) (rep : ∀ r∈c.primeFactors,2≤c.factorization r)
    (ordinary : ∀r∈c.primeFactors,r%3=1) (a : ℕ) (S : Finset ℕ)
    (ha : 11≤a) (hm : a%4=3) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏r∈(2^a*c).primeFactors,(1+r^(2^a*c).factorization r))*
      (∏p∈S,(1+p))=(2*(2^a*c))*(∏p∈S,p)) :
    2≤c.primeFactors.card ∧ (1:ℚ)/39 < (∑r∈c.primeFactors, 1/(r:ℚ)) ∧
      ∃z∈c.primeFactors, 43≤z ∧ z%24=19 ∧ z∣2^a+1 := by
  apply of_mass_witness
  · exact lt_of_not_ge fun sparse =>
      (SparseSharpConclusion.excludes c hc rep ordinary sparse a S ha hm pr) bal
  · exact HalfSparse.ordinary_seed hc (by omega) hm ordinary pr bal

end SharpChild

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H2_R2.H1 := SharpChild.necessary
