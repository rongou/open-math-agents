import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Stackcalw
-- H2 := ∃ B : ℕ, ∀ Q : Finset ℕ,     (∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) →     let b := ∑ p ∈ Q, (p + 1).factorization 2     Odd (b + 7) → (b + 7).factorization 3 = 1 →     (∑ p ∈ Q, (p + 1).factorization 3) = 3 →     (2 ^ (b + 7) + 1) * (∏ p ∈ Q, (p + 1)) = 2 ^ b * 243 * (∏ p ∈ Q, p) →     Q ≠ ∅ → b + 7 ≤ B
--
-- This step follows from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2,
-- already proved by @NonEstSpes (proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean, PR 44930).
-- Everything before the final theorem is that proof (credit @NonEstSpes and the sources it names),
-- copied with its last theorem renamed OMAParent.parentSolution; only the final theorem is new.

/-!
# The residual 243 balance at 3 exactly dividing the binary exponent

Two different prime divisors of the binary seed are 3 modulo 8. Each
requires either its own unit of successor valuation at 3 or a unique
prime equal to 2 modulo 3. This criterion, inspired by @aroth01's
special-root argument on board note 89547, is applied to every prefix
of the ordered support. The abundance of the unseen part is bounded by
the disjoint-path estimate of the registered ancestor. The interval
enumeration and every arithmetic leaf are checked by the Lean kernel.
The work was described in notes 203622 and 209073.
-/

namespace Residual1539


def cap (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
def weight : ℕ → ℚ
  | 3 => 1/1
  | 7 => 96/77
  | 11 => 9/8
  | 13 => 12/11
  | 31 => 256/243
  | 43 => 33/32
  | 61 => 248/243
  | 103 => 78/77
  | 127 => 96/95
  | p => cap p

lemma cap_antitone {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) : cap k ≤ cap j := by
  have h : (2 : ℚ) ≤ j := by exact_mod_cast hj
  have g : (j : ℚ) ≤ k := by exact_mod_cast hjk
  unfold cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma wt_upper (p : ℕ) : weight p ≤ cap p := by
  unfold weight
  split <;> first | exact le_rfl | norm_num [cap]

lemma wt_lower {p : ℕ} (hp : 5 ≤ p) : 1 + 1/(p : ℚ) ≤ weight p := by
  unfold weight
  split <;> try (expose_names; first | omega | norm_num)
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast hp
  unfold cap
  rw [le_div_iff₀ (by linarith)]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  nlinarith

lemma step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hd : c ∣ p+1)
    (hdbl : 2*c ≤ p+1) : (1+1/(c : ℚ))*weight p ≤ weight c := by
  have hm (j : ℕ) (h : j ≤ p) (hj : 2 ≤ j) : weight p ≤ cap j :=
    (wt_upper _).trans (cap_antitone hj h)
  by_cases h7 : c = 7
  · subst c
    by_cases hh : p = 13
    · subst p; norm_num [weight,cap]
    have hj : 27 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 7*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 27 hj (by decide)) (show 0 ≤ 1 + 1/(7:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h11 : c = 11
  · subst c
    by_cases hh : p = 43
    · subst p; norm_num [weight,cap]
    have hj : 65 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 11*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 65 hj (by decide)) (show 0 ≤ 1 + 1/(11:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h13 : c = 13
  · subst c
    by_cases hh : p = 103
    · subst p; norm_num [weight,cap]
    have hj : 155 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 11 := by omega
      have hpval : p = 13*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 155 hj (by decide)) (show 0 ≤ 1 + 1/(13:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h31 : c = 31
  · subst c
    by_cases hh : p = 61
    · subst p; norm_num [weight,cap]
    have hj : 123 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 31*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 123 hj (by decide)) (show 0 ≤ 1 + 1/(31:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h43 : c = 43
  · subst c
    have hj : 257 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 43*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 257 hj (by decide)) (show 0 ≤ 1 + 1/(43:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h61 : c = 61
  · subst c
    have hj : 487 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 7 := by omega
      have hpval : p = 61*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 487 hj (by decide)) (show 0 ≤ 1 + 1/(61:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h103 : c = 103
  · subst c
    have hj : 617 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 103*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 617 hj (by decide)) (show 0 ≤ 1 + 1/(103:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h127 : c = 127
  · subst c
    have hj : 761 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 127*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 761 hj (by decide)) (show 0 ≤ 1 + 1/(127:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  have h3 : c ≠ 3 := by omega
  have he : weight c = cap c := by unfold weight; split <;> first | rfl | omega
  rw [he]
  apply (mul_le_mul_of_nonneg_left (wt_upper p) (show (0:ℚ) ≤ 1+1/(c:ℚ) by exact add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))).trans
  have hc' : (5 : ℚ) ≤ c := by exact_mod_cast hc
  have hd' : 2*(c : ℚ) ≤ p+1 := by exact_mod_cast hdbl
  have heq : 1+1/(c : ℚ) = (c+1)/c := by field_simp
  unfold cap
  rw [heq, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith : (0:ℚ) < c) (by linarith : (0:ℚ) < p-1)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℚ)+1) (by linarith : 0 ≤ (p:ℚ)+1-2*c)]

end Residual1539

namespace ExceptionalLeaf

theorem unique_three {Q : Finset ℕ}
    (hv : (∑ p ∈ Q, (p+1).factorization 3) = 1) :
    ∃! q : ℕ, q ∈ Q ∧ 3 ∣ q+1 := by
  classical
  have hpos : ∃ p ∈ Q, 0 < (p+1).factorization 3 := by
    by_contra! hz
    have z : (∑ p ∈ Q, (p+1).factorization 3) = 0 :=
      Finset.sum_eq_zero (fun p hp ↦ Nat.eq_zero_of_le_zero (hz p hp))
    omega
  obtain ⟨q,hq,hqpos⟩ := hpos
  have hqd : 3 ∣ q+1 := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  refine ⟨q,⟨hq,hqd⟩,?_⟩
  rintro p ⟨hp,hpd⟩
  by_contra hne
  have hppos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpd
  have Herase := Finset.sum_erase_add Q (fun x : ℕ ↦ (x+1).factorization 3) hq
  have Hle : (p+1).factorization 3 ≤ ∑ x ∈ Q.erase q, (x+1).factorization 3 :=
    Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,hp⟩)
  have heq : (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 = 1 :=
    Herase.trans hv
  have hlow : 1 + 1 ≤ (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 :=
    Nat.add_le_add (Nat.le_trans hppos Hle) hqpos
  rw [heq] at hlow
  omega

theorem classify {Q : Finset ℕ} {q : ℕ} (hq : q ∈ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ 1)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3)
    (hnon : ¬ ∃ j : ℕ, q+1 = 2^j) :
    q+1 = 3 * 2^((q+1).factorization 2) := by
  have hle : (q+1).factorization 3 ≤ 1 := by
    exact (Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) hq).trans hv
  have hz (r : ℕ) (h2 : r ≠ 2) (h3 : r ≠ 3) : (q+1).factorization r = 0 := by
    by_cases hp : r.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ (hprimes r hp hd).elim h2 h3)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  have hs : (q+1).factorization 3 = 1 := by
    by_contra hne
    have h0 : (q+1).factorization 3 = 0 := by omega
    apply hnon
    refine ⟨(q+1).factorization 2, Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (pow_ne_zero _ (by decide : 2 ≠ 0)) ?_⟩
    intro r
    rw [Nat.prime_two.factorization_pow]
    by_cases hr : r=2
    · subst r; simp
    · by_cases h3 : r=3
      · subst r; simpa using h0
      · simpa [hr,Ne.symm hr] using hz r hr h3
  apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (by positivity)
  intro r
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) (pow_ne_zero _ (by decide : 2 ≠ 0)),
    Nat.prime_three.factorization,Nat.prime_two.factorization_pow,Finsupp.add_apply]
  by_cases h2 : r=2
  · subst r; simp
  by_cases h3 : r=3
  · subst r; simpa using hs
  simpa [h2,h3,Ne.symm h2,Ne.symm h3] using hz r h2 h3

theorem eleven_or_large {q j : ℕ} (h2 : q ≠ 2) (h5 : q ≠ 5) (h23 : q ≠ 23)
    (h : q+1 = 3*2^j) : q = 11 ∨ 47 ≤ q := by
  by_cases hj : 4 ≤ j
  · have hl : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    omega
  · interval_cases j <;> norm_num at h <;> omega

end ExceptionalLeaf

namespace ExceptionalLeaf
open Residual1539

theorem leaf_product {Q E : Finset ℕ} (hsub : E ⊆ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ 1)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ))
    (hfac : ∀ q ∈ E, ∀ c : ℕ, c.Prime → c ∣ q+1 → c = 2 ∨ c = 3)
    (hnon : ∀ q ∈ E, ¬ ∃ j : ℕ, q+1 = 2^j) :
    (∏ q ∈ E, weight q) ≤ max (weight 11) (48/46 : ℚ) := by
  classical
  by_cases h : E.Nonempty
  · obtain ⟨q,hq⟩ := h
    have hc := classify (hsub hq) hv (hfac q hq) (hnon q hq)
    have hd : 3 ∣ q+1 := by rw [hc]; exact dvd_mul_right .. 
    have hpos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
    have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) (hsub hq)
    obtain ⟨p,hp,hu⟩ := unique_three (Q := Q) (Nat.le_antisymm hv (hpos.trans_le hle))
    have heq (r : ℕ) (hr : r ∈ E) : r = p := by
      have hh := classify (hsub hr) hv (hfac r hr) (hnon r hr)
      exact hu _ ⟨hsub hr,⟨_,hh⟩⟩
    have hsingle : E = {q} := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_singleton.mpr ((heq x hx).trans (heq q hq).symm)
      · rintro hx
        exact (Finset.mem_singleton.mp hx) ▸ hq
    rw [hsingle,Finset.prod_singleton]
    have hq' := (hQ q (hsub hq)).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hq'
    rcases eleven_or_large hq'.1 hq'.2.2.1 hq'.2.2.2.2.1
      (classify (hsub hq) hv (hfac q hq) (hnon q hq)) with h11 | h47
    · rw [h11]; exact le_max_left _ _
    · apply le_trans ((wt_upper _).trans (cap_antitone (j := 47) (by decide) h47))
      apply le_trans _ (le_max_right _ _)
      norm_num [cap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty]
    exact le_trans (by norm_num : (1:ℚ) ≤ 48/46) (le_max_right _ _)

end ExceptionalLeaf

namespace Residual1539

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem residual_paths (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 5, 19, 23, 137, 547} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 7 * weight 31 * weight 127 * (2048 / 2047)) *
        max (weight 11) (48 / 46 : ℚ) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  have pos {p} (hp : p ∈ Q) : 0 < weight p := by
    have hx := wt_lower (hbig hp)
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, weight q := by
    apply path_bound g weight Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wt_lower (hbig hp)
    · exact fun p hp hc ↦ step (hbig hc) (hQ p hp).1 (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound weight M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), wt_upper q⟩)
    (by norm_num [weight])
  have hE := ExceptionalLeaf.leaf_product (heL.trans hL) hv hQ
    (fun q hq ↦ hfac (heL hq)) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
  have hsplit : (∏ q ∈ M, weight q) * (∏ q ∈ E, weight q) = ∏ q ∈ L, weight q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) weight
  rw [show weight 3 = 1 by norm_num [weight], one_mul] at hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hM hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [weight])
end Residual1539

namespace Residual243
open Finset
theorem balance {a b : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (c : ℕ) (hc : c.Prime) (hc5 : 5 ≤ c)
    (hE : (2 ^ a + 1) * (∏ p ∈ Q, (p+1)) = 2 ^ b * 243 * (∏ p ∈ Q, p)) :
    (2 ^ a + 1).factorization c + (∑ p ∈ Q, (p+1).factorization c) =
      (if c ∈ Q then 1 else 0) := by
  classical
  have hpQ : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp ↦ (hQ p hp).pos)
  have hsQ : 0 < ∏ p ∈ Q, (p+1) := Finset.prod_pos (fun p _ ↦ Nat.succ_pos p)
  have h2 : ((2:ℕ)^b).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_pow h)
    omega
  have h243 : (243 : ℕ).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [show (243:ℕ)=3^5 by decide]
    intro h
    have := Nat.le_of_dvd (by decide : 0<3) (hc.dvd_of_dvd_pow h)
    omega
  have hprod : (∏ p ∈ Q, p).factorization c = if c ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp ↦ (hQ p hp).ne_zero)]
    calc (∑ p ∈ Q, p.factorization c) = ∑ p ∈ Q, (if p = c then 1 else 0) := by
           apply Finset.sum_congr rfl
           intro p hp
           rw [(hQ p hp).factorization, Finsupp.single_apply]
         _ = _ := by simp
  have he := congrArg (fun n : ℕ ↦ n.factorization c) hE
  change ((2 ^ a + 1) * (∏ p ∈ Q, (p+1))).factorization c =
    (2 ^ b * 243 * (∏ p ∈ Q, p)).factorization c at he
  rw [Nat.factorization_mul (a := 2^a + 1) (by positivity) hsQ.ne',
      Nat.factorization_mul (a := 2^b * 243) (by positivity) hpQ.ne',
      Nat.factorization_mul (a := 2^b) (b := 243) (by positivity) (by decide)] at he
  simpa only [Finsupp.add_apply, h2, h243, hprod, zero_add,
    Nat.factorization_prod_apply (g := fun p : ℕ ↦ p+1) (fun p _ ↦ Nat.succ_ne_zero p)] using he

theorem closure {a b : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q := by
  intro c hc hc5 q hq hd
  have hb := balance hQ c hc hc5 hE
  have hpos : 0 < (q+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  have hle : (q+1).factorization c ≤ ∑ p ∈ Q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) hq
  have hmem : c ∈ Q := by
    by_contra h
    rw [if_neg h] at hb
    omega
  rw [if_pos hmem] at hb
  refine ⟨hmem, ?_⟩
  intro r hr hrd
  by_contra hne
  have hrpos : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) hrd
  have hrle : (r+1).factorization c ≤ ∑ p ∈ Q.erase q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hsplit := Finset.sum_erase_add Q (fun p : ℕ ↦ (p+1).factorization c) hq
  omega

theorem seed {a b c : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hc : c.Prime) (hc5 : 5 ≤ c) (hd : c ∣ 2^a+1) :
    c ∈ Q ∧ ∀ r ∈ Q, ¬ c ∣ r+1 := by
  have hv := balance hQ c hc hc5 hE
  have hpos : 0 < (2^a+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hm : c ∈ Q := by by_contra h; rw [if_neg h] at hv; omega
  refine ⟨hm,?_⟩
  rw [if_pos hm] at hv
  intro r hr h
  have hpos' : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) h
  have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization c)
    (fun _ _ ↦ Nat.zero_le _) hr
  omega

end Residual243

namespace Residual243
open Finset

theorem product_contradiction {Q : Finset ℕ} {b : ℕ}
    (hb : 4 ≤ b) (hQ : ∀ p ∈ Q, 0 < p)
    (hprod : ∏ p ∈ Q, (1+1/(p:ℚ)) ≤ 1893/1000)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) : False := by
  have hratio : (∏ p ∈ Q, (1+1/(p:ℚ))) =
      (∏ p ∈ Q, ((p:ℚ)+1)) / ∏ p ∈ Q, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : (0:ℚ) < p := by exact_mod_cast hQ p h
    field_simp
  rw [hratio, div_le_iff₀ (Finset.prod_pos fun p h => by exact_mod_cast hQ p h)] at hprod
  have hE' : ((2:ℚ)^(b+7)+1) * (∏ p ∈ Q, ((p:ℚ)+1)) =
      2^b * 243 * (∏ p ∈ Q, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hE
  have hp : 0 < ∏ p ∈ Q, (p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hQ p h
  have hz : (2:ℚ)^4 ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb
  have hr : (2:ℚ)^(b+7)+1 ≤ (2049/16)*2^b := by rw [pow_add]; norm_num at hz ⊢; linarith
  have hf : (0:ℚ) ≤ ∏ p ∈ Q, ((p:ℚ)+1) := Finset.prod_nonneg fun p _ => by positivity
  have h₁ := mul_le_mul_of_nonneg_right hr hf
  have h₂ := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2049/16:ℚ)*2^b by positivity)
  have h₃ := mul_pos (show 0 < (2:ℚ)^b by positivity) hp
  linarith

private theorem strip {Q F : Finset ℕ} {b : ℕ} (hb : 4 ≤ b)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (sub : F ⊆ Q) (h5 : 5 ∈ F) (h19 : 19 ∈ F)
    (cost : 3 ≤ ∑ p ∈ F, (p+1).factorization 3)
    (ratio : ∏ p ∈ F, (1+1/(p:ℚ)) ≤ 1266/1000)
    (taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1) : False := by
  classical
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs ⊢
    exact ⟨h,hs.1,hs.2.1,fun e => hf (e ▸ h5),fun e => hf (e ▸ h19),hs.2.2⟩
  have budget : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_paths R hR budget (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun s hs hsd => (hc c hp h5 r (qr hr) hd).2 s (qr hs) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 299/200 :=
    rp.trans (by norm_num [Residual1539.weight])
  apply product_contradiction hb (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)


/-- For odd exponents on the residual 243 balance, neither 11 nor 13
can divide the exponent. This uses only an upper bound of four on the
total three-adic valuation of the successors. -/
theorem exclude_eleven_thirteen {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7))
    (hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 11 ∣ b+7 ∧ ¬ 13 ∣ b+7 := by
  have pr := fun p hp => (hQ p hp).1
  have hc := closure pr hE
  have lift {d c : ℕ} (hseed : c ∣ 2^d+1) (hd : d ∣ b+7) : c ∣ 2^(b+7)+1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk] at ha ⊢
    rw [pow_mul]
    exact hseed.trans (by simpa only [one_pow] using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2^d) 1)
  have lower {d : ℕ} (h : d ∣ b+7) : d ≤ b+7 := Nat.le_of_dvd (by omega) h
  have val5 : 1 ≤ (5+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have val683 : 2 ≤ (683+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  constructor
  · intro h11
    have hs := lift (d:=11) (c:=683) (by decide) h11
    have hp := (seed pr hE (by norm_num : Nat.Prime 683) (by decide) hs).1
    have h19 := (hc 19 (by decide) (by decide) 683 hp (by decide)).1
    have h5 := (hc 5 (by decide) (by decide) 19 h19 (by decide)).1
    have lo := lower h11
    apply strip (F:={5,19,683}) (by omega) hQ hE hfour (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
      (by decide) (by decide)
      (by norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at val5 val683 ⊢ <;> omega)
      (by norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton])
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact Or.inr ⟨19,by decide,by decide⟩
    · exact Or.inr ⟨683,by decide,by decide⟩
    · exact Or.inl hs
  · intro h13
    have hs := lift (d:=13) (c:=2731) (by decide) h13
    have hp := (seed pr hE (by norm_num : Nat.Prime 2731) (by decide) hs).1
    have h683 := (hc 683 (by norm_num) (by decide) 2731 hp (by decide)).1
    have h19 := (hc 19 (by decide) (by decide) 683 h683 (by decide)).1
    have h5 := (hc 5 (by decide) (by decide) 19 h19 (by decide)).1
    have lo := lower h13
    apply strip (F:={5,19,683,2731}) (by omega) hQ hE hfour (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      (by decide) (by decide)
      (by norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at val5 val683 ⊢ <;> omega)
      (by norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton])
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨19,by decide,by decide⟩
    · exact Or.inr ⟨683,by decide,by decide⟩
    · exact Or.inr ⟨2731,by decide,by decide⟩
    · exact Or.inl hs
end Residual243

namespace Residual1539
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem residual_fifteen (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 7} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 31 * weight 127 * (2048 / 2047)) * (4/3) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  let w := fun x : ℕ => if x = 5 then (4/3 : ℚ) else if x = 7 then 1 else weight x
  have wold (x : ℕ) : w x ≤ weight x := by
    by_cases h : x=5
    · subst x; norm_num [w,weight,cap]
    by_cases h' : x=7
    · subst x; norm_num [w,weight]
    simp [w,h,h']
  have wlow {x} (hx : x ∈ Q) : 1+1/(x:ℚ) ≤ w x := by
    have h7 : x ≠ 7 := fun h => (hQ x hx).2 (by simp [h])
    by_cases h : x=5
    · subst x; norm_num [w]
    simpa [w,h,h7] using wt_lower (hbig hx)
  have wstep {q c} (hq : q ∈ Q) (hc : c ∈ Q) (hd : c ∣ q+1) (dbl : 2*c ≤ q+1) :
      (1+1/(c:ℚ))*w q ≤ w c := by
    have h7 : c ≠ 7 := fun h => (hQ c hc).2 (by simp [h])
    by_cases h5 : c=5
    · subst c
      have bound : 19 ≤ q := by
        by_contra! h
        have hp := (hQ q hq).1
        interval_cases q <;> first | omega | (norm_num at hp; done) | (norm_num at hd; done)
      have h := (wold q).trans ((wt_upper q).trans (cap_antitone (by decide : 2 ≤ 19) bound))
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/5)).trans (by norm_num [w,cap])
    calc
      _ ≤ (1+1/(c:ℚ))*weight q := mul_le_mul_of_nonneg_left (wold q) (by positivity)
      _ ≤ weight c := step (hbig hc) (hQ q hq).1 hd dbl
      _ = _ := by simp [w,h5,h7]
  have pos {p} (hp : p ∈ Q) : 0 < w p := by
    have hx := wlow hp
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, w q := by
    apply path_bound g w Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wlow hp
    · exact fun p hp hc ↦ wstep hp hc (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound w M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), (wold q).trans (wt_upper q)⟩)
    (by norm_num [w,weight])
  have hE : (∏ q ∈ E, w q) ≤ 4/3 := by
    by_cases hn : E.Nonempty
    · obtain ⟨q,hq⟩ := hn
      have tr (x : ℕ) (hx : x ∈ E) : 3 ∣ x+1 := by
        have e := ExceptionalLeaf.classify (hL (heL hx)) hv (hfac (heL hx)) (Finset.mem_filter.mp hx).2
        rw [e]; exact dvd_mul_right ..
      have val := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (tr q hq)
      have le := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) (hL (heL hq))
      obtain ⟨u,_,hu⟩ := ExceptionalLeaf.unique_three (Q:=Q) (Nat.le_antisymm hv (by exact val.trans_le le))
      have uniq (x : ℕ) (hx : x ∈ E) := hu x ⟨hL (heL hx),tr x hx⟩
      have eq : E = {q} := by
        ext x
        constructor
        · intro hx; exact Finset.mem_singleton.mpr ((uniq x hx).trans (uniq q hq).symm)
        · intro hx; exact Finset.mem_singleton.mp hx ▸ hq
      rw [eq,Finset.prod_singleton]
      by_cases h5 : q=5
      · subst q; norm_num [w]
      have hlo := hbig (hL (heL hq))
      have hp := (hQ q (hL (heL hq))).1
      have seven : 7 ≤ q := by
        by_contra! h
        have : q=6 := by omega
        subst q; norm_num at hp
      exact ((wold q).trans ((wt_upper q).trans (cap_antitone (by decide : 2 ≤ 7) seven))).trans (by norm_num [cap])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.prod_empty]; norm_num
  have hsplit : (∏ q ∈ M, w q) * (∏ q ∈ E, w q) = ∏ q ∈ L, w q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) w
  have hMb : (∏ q ∈ M, w q) ≤ weight 31 * weight 127 * (2048/2047) := by
    simpa [w,weight] using hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hMb hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [w,weight])
end Residual1539

namespace Residual243
open Finset
theorem exclude_fifteen {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 15 ∣ b+7 := by
  classical
  intro hd
  have lo : 15 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^15+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^15) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs11 := lift 11 (by decide)
  have hs331 := lift 331 (by decide)
  have h11 := (seed prime hE (by norm_num : Nat.Prime 11) (by decide) hs11).1
  have h331 := (seed prime hE (by norm_num : Nat.Prime 331) (by decide) hs331).1
  have h83 := (hc 83 (by norm_num) (by decide) 331 h331 (by decide)).1
  have h7 := (hc 7 (by norm_num) (by decide) 83 h83 (by decide)).1
  let F : Finset ℕ := {7,11,83,331}
  have sub : F ⊆ Q := by intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1 := by
    intro c h
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨83,by decide,by decide⟩
    · exact Or.inl hs11
    · exact Or.inr ⟨331,by decide,by decide⟩
    · exact Or.inl hs331
  have p11 : 1 ≤ (11+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p83 : 1 ≤ (83+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have cost : 2 ≤ ∑ p ∈ F, (p+1).factorization 3 := by
    norm_num [F,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at p11 p83 ⊢
    omega
  have ratio : (∏ p ∈ F, (1+1/(p:ℚ))) ≤ 127/100 := by
    norm_num [F,Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton]
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,7} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hs hf ⊢
    exact ⟨h,hs.1,hs.2.1,hf.1⟩
  have left : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_fifteen R hR left (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun q hq hsd => (hc c hp h5 r (qr hr) hd).2 q (qr hq) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 143/100 := rp.trans (by norm_num [Residual1539.weight])
  apply product_contradiction (by omega) (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)
end Residual243

namespace Residual243
theorem exclude_twentyone {Q : Finset ℕ} {b : ℕ}
    (prime : ∀ p ∈ Q, p.Prime) (ha : Odd (b+7))
    (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 3)
    (E : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 21 ∣ b+7 := by
  classical
  rintro ⟨k,hk⟩
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^21+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^21) 1)
  have hc := closure prime E
  have h43 := (seed prime E (by norm_num : Nat.Prime 43) (by decide) (lift 43 (by decide))).1
  have h5419 := (seed prime E (by norm_num : Nat.Prime 5419) (by decide) (lift 5419 (by decide))).1
  have h11 := (hc 11 (by decide) (by decide) 43 h43 (by decide)).1
  have h5 := (hc 5 (by decide) (by decide) 5419 h5419 (by decide)).1
  have h271 := (hc 271 (by norm_num) (by decide) 5419 h5419 (by decide)).1
  have h17 := (hc 17 (by decide) (by decide) 271 h271 (by decide)).1
  have sub : ({5,11,17} : Finset ℕ) ⊆ Q := by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) sub (by intros; omega)
  have p5 : 1 ≤ (5+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p11 : 1 ≤ (11+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p17 : 2 ≤ (17+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at le p5 p11 p17
  omega
end Residual243

namespace ResidualCyclo

theorem cast_pow_neg {p e : ℕ} (h : p ∣ 2^e+1) : (2 : ZMod p)^e = -1 := by
  have hzero := (ZMod.natCast_eq_zero_iff (2^e+1) p).mpr h
  push_cast at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem prime_classes {p e : ℕ} (hp : p.Prime) (he : Odd e) (h : p ∣ 2^e+1) :
    p%8=1 ∨ p%8=3 := by
  have hepos : 0 < e := he.pos
  have hp2 : p ≠ 2 := by
    rintro rfl
    have ht := dvd_pow_self 2 hepos.ne'
    omega
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  obtain ⟨k,hk⟩ := he
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  have hpow := cast_pow_neg h
  calc
    (-2 : ZMod p) = 2 * (2:ZMod p)^e := by rw [hpow]; ring
    _ = (2:ZMod p)^(e+1) := (pow_succ' ..).symm
    _ = (2:ZMod p)^(k+1) * 2^(k+1) := by rw [← pow_add]; congr 1; omega

private theorem prime_product_one : ∀ m : ℕ, m ≠ 0 →
    (∀ p, p.Prime → p ∣ m → p%8=1) → m%8=1 := by
  apply Nat.recOnMul
  · simp
  · intro _ _; decide
  · intro p hp _ hall
    exact hall p hp dvd_rfl
  · intro x y hx hy hm hall
    rw [Nat.mul_mod,hx (left_ne_zero_of_mul hm) (fun p hp hd => hall p hp (hd.trans (dvd_mul_right ..))),
      hy (right_ne_zero_of_mul hm) (fun p hp hd => hall p hp (hd.trans (dvd_mul_left ..)))]

theorem extract {m e : ℕ} (hm : m%8=3) (he : Odd e) (hd : m ∣ 2^e+1) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p%8=3 := by
  by_contra! h
  have hh := prime_product_one m (by omega) fun p hp hd' =>
    (prime_classes hp he (hd'.trans hd)).resolve_right (h p hp hd')
  omega

theorem residues9 {l : ℕ} (hl : l.Prime) (h17 : 17 ≤ l) : 2^l%9=2 ∨ 2^l%9=5 := by
  have hl2 := hl.odd_of_ne_two (by omega)
  have h3 : ¬3 ∣ l := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h
    omega
  obtain ⟨k,hk⟩ := hl2
  have hmod : l%6=1 ∨ l%6=5 := by omega
  have hpow : 2^l%9=2^(l%6)%9 := by
    conv_lhs => rw [← Nat.div_add_mod l 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  rcases hmod with h|h <;> rw [hpow,h] <;> decide

theorem factors {l : ℕ} (hl : l.Prime) (h17 : 17 ≤ l) :
    let x := 2^l
    let y := x^2-x+1
    ∃ p r, p.Prime ∧ r.Prime ∧ p%8=3 ∧ r%8=3 ∧ p≠3 ∧ r≠3 ∧ p≠r ∧
      p ∣ (x+1)/3 ∧ r ∣ y/3 ∧ p ∣ x+1 ∧ r ∣ y ∧ r ∣ 2^(3*l)+1 := by
  dsimp only
  let x := 2^l
  let y := x^2-x+1
  have hx : 1 ≤ x := Nat.one_le_two_pow
  have hx2 : x ≤ x^2 := by simpa [pow_two] using Nat.mul_le_mul_left x hx
  have hx3 : 3 ∣ x+1 := by
    rcases residues9 hl h17 with h|h <;> dsimp [x] <;> omega
  have hy9 : y%9=3 := by
    have hsum : y+x = x*x+1 := by dsimp [y]; rw [← pow_two]; omega
    have hh := congrArg (·%9) hsum
    rw [Nat.add_mod,Nat.add_mod (x*x) 1,Nat.mul_mod] at hh
    rcases residues9 hl h17 with h|h <;> change x%9 = _ at h <;> rw [h] at hh <;> omega
  have hy3 : 3 ∣ y := by omega
  have hx8 : 8 ∣ x := pow_dvd_pow 2 (show 3 ≤ l by omega)
  have hy8 : y%8 = 1 := by
    obtain ⟨k,hk⟩ := hx8
    have h : y = 8*(k*(x-1))+1 := by
      dsimp [y]
      have heq : x*(x-1) = x^2-x := by rw [Nat.mul_sub,pow_two,mul_one]
      rw [← heq]
      nth_rw 1 [hk]
      ring
    omega
  have c1 : (x+1)/3 %8=3 := by omega
  have c2 : y/3 %8=3 := by omega
  have prod : (x+1)*y = 2^(3*l)+1 := by
    rw [Nat.mul_comm 3 l,pow_mul]
    change (x+1)*y = x^3+1
    have eq : y + x = x*x+1 := by dsimp [y]; rw [← pow_two]; omega
    nlinarith only [congrArg (fun t : ℕ => (x+1)*t) eq,eq]
  have ho := hl.odd_of_ne_two (show l≠2 by omega)
  have hd1 := Nat.div_dvd_of_dvd hx3
  have hd2 := Nat.div_dvd_of_dvd hy3
  obtain ⟨p,hp,hpd,hp8⟩ := extract c1 ho hd1
  obtain ⟨r,hr,hrd,hr8⟩ := extract c2 ((by decide : Odd 3).mul ho)
    (hd2.trans (prod ▸ dvd_mul_left y (x+1)))
  have hra : r ∣ y := hrd.trans hd2
  have hpa : p ∣ x+1 := hpd.trans hd1
  have hr3 : r≠3 := by rintro rfl; omega
  have hp3 : p≠3 := by
    rintro rfl
    rcases residues9 hl h17 with h|h <;> change x%9 = _ at h <;> omega
  have disj : p ≠ r := by
    rintro rfl
    have e : y+2*(x+1) = (x+1)*x+3 := by
      have hy : y+x = x*x+1 := by dsimp [y]; rw [← pow_two]; omega
      nlinarith only [hy]
    have hsum := Nat.dvd_add hra (dvd_mul_of_dvd_right hpa 2)
    rw [e] at hsum
    have hp' := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa x)).mp hsum
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp')
  exact ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,disj,hpd,hrd,hpa,hra,hra.trans (prod ▸ dvd_mul_left y (x+1))⟩

end ResidualCyclo

namespace ResidualCyclo
private theorem odd_pow_succ_dvd {d a : ℕ} (hd : d ∣ a) (ha : Odd a) :
    2^d+1 ∣ 2^a+1 := by
  obtain ⟨z,rfl⟩ := hd
  have hz := (Nat.odd_mul.mp ha).2
  rw [pow_mul]
  simpa only [one_pow] using hz.nat_add_dvd_pow_add_pow (2^d) 1

theorem two_roots {l a : ℕ} (hl : l.Prime) (h17 : 17 ≤ l) (ha : Odd a)
    (h3 : 3 ∣ a) (hla : l ∣ a/3) :
    ∃ p r, p.Prime ∧ r.Prime ∧ p%8=3 ∧ r%8=3 ∧ p≠3 ∧ r≠3 ∧ p≠r ∧
      p ∣ 2^a+1 ∧ r ∣ 2^a+1 := by
  obtain ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,hne,_,_,hpd,_,hrd⟩ := factors hl h17
  have h3l : 3*l ∣ a := by
    have hh := Nat.mul_dvd_mul_left 3 hla
    rwa [Nat.mul_div_cancel' h3] at hh
  exact ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,hne,hpd.trans (odd_pow_succ_dvd
    ((dvd_mul_left l 3).trans h3l) ha),hrd.trans (odd_pow_succ_dvd h3l ha)⟩
end ResidualCyclo

namespace ResidualCyclo
private theorem period_pow {m h : ℕ} (hm : 2^h % m = 1) (k : ℕ) :
    2^k % m = 2^(k%h) % m := by
  conv_lhs => rw [← Nat.div_add_mod k h,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,hm]
  simp

theorem root_size {p a : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp3 : p%3=1)
    (hd : p ∣ 2^a+1) (h9 : ¬ 9 ∣ a) (h7 : ¬ 7 ∣ a) : 44 ≤ p := by
  by_contra! h
  have alt : p=19 ∨ p=43 := by omega
  rcases alt with rfl|rfl
  · have hh := period_pow (m:=19) (h:=18) (by decide) a
    have data : ∀ j : Fin 18, (2^j.val)%19=18 → j.val=9 := by decide
    have hrem := data ⟨a%18,Nat.mod_lt _ (by decide)⟩ (by change 2^(a%18)%19=18; omega)
    change a%18=9 at hrem
    omega
  · have hh := period_pow (m:=43) (h:=14) (by decide) a
    have data : ∀ j : Fin 14, (2^j.val)%43=42 → j.val=7 := by decide
    have hrem := data ⟨a%14,Nat.mod_lt _ (by decide)⟩ (by change 2^(a%14)%43=42; omega)
    change a%14=7 at hrem
    omega
end ResidualCyclo

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N) (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def score (X : List ℕ) : ℕ := budget X + ((avail X).filter fun q =>
  q%3==2 || (q%3==1 && q%8==3 && decide (44≤q))).length
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

private def smallFs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
private def bigFs : List ℕ := [59, 61, 71, 83, 89, 97, 101, 113, 127, 131, 139, 149, 167, 181, 199, 229, 241, 271, 277, 523, 643, 683, 739, 743, 967, 1021, 1163, 1423, 1531, 2647]
private def W1 : ℕ := 16294579238595022365
private def W2 : ℕ := 14984360712651998204014200191645393301286624105778213686939281043638869971

private def checkW (W : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  let g := Nat.gcd p W
  if Nat.blt 1 g then
    if Nat.blt g p then true
    else fs.any fun d => Nat.blt 1 d && Nat.blt d p && p % d == 0
  else false

private def isComp (p : ℕ) : Bool :=
  (Nat.blt 3 p && p % 3 == 0) || (Nat.blt 5 p && p % 5 == 0) ||
  checkW W1 smallFs p || checkW W2 bigFs p

private def screenP (N p : ℕ) : Bool :=
  Nat.blt p N || p == 23 || p == 137 || p == 547 || isComp p

private def findMin (N : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | p :: ps, m => findMin N ps (if Nat.blt p m && !screenP N p then p else m)

private def goodUpperB (X : List ℕ) (N a : ℕ) : Bool :=
  Nat.blt (128 * (2 ^ 64 + 1) * num X * (N + 1) ^ (a + 1))
    (243 * 2 ^ 64 * X.prod * (N - 1) ^ a * (N - 3))

private def search (k : List ℕ → ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, X, N =>
    if k X N then true
    else
      let av := avail X
      let b := budget X
      if Nat.blt (b + (av.filter fun q =>
          q % 3 == 2 || (q % 3 == 1 && q % 8 == 3 && Nat.ble 44 q)).length) 2 then true
      else if Nat.ble (243 * X.prod) (128 * num X) then true
      else if goodUpperB X N (av.length + b) then true
      else
        let M := findMin N (raw N b av) (2 * N - 1)
        if Nat.blt M (2 * N - 1) then
          if goodUpperB X M (av.length + b) then true
          else search k fuel (M :: X) (M + 1) && search k fuel X (M + 1)
        else search k fuel X (2 * N - 1)

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ 2*N := Nat.lt_two_pow_self.le.trans hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547
  capacity : ∀ X N, Prefix Q X N → 2 ≤ score X
  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

private theorem checkW_not_prime {W : ℕ} {fs : List ℕ} {p : ℕ}
    (h : checkW W fs p = true) : ¬ p.Prime := by
  intro hp; unfold checkW at h; dsimp only at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      rw [Nat.blt_eq] at h1 h2
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p W) with he | he <;> omega
    · simp only [List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
      obtain ⟨d, _, ⟨h1d, hdp⟩, hm⟩ := h
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl <;> omega
  · contradiction

private theorem isComp_not_prime {p : ℕ} (h : isComp p = true) : ¬ p.Prime := by
  intro hp
  simp only [isComp, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  rcases h with ((⟨h3, hm⟩ | ⟨h5, hm⟩) | h1) | h2
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with he | he <;> omega
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with he | he <;> omega
  · exact checkW_not_prime h1 hp
  · exact checkW_not_prime h2 hp

private theorem findMin_le (N : ℕ) : ∀ ps m, findMin N ps m ≤ m
  | [], _ => le_rfl
  | p :: ps, m => (findMin_le N ps _).trans (by
      split
      · rename_i h; simp only [Bool.and_eq_true, Nat.blt_eq] at h; omega
      · exact le_rfl)

private theorem findMin_ge (N : ℕ) : ∀ ps m, N ≤ m → N ≤ findMin N ps m
  | [], _, hm => hm
  | p :: ps, m, hm => findMin_ge N ps _ (by
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', screenP, Bool.or_eq_false_iff] at h
        have hlt : ¬ p < N := by rw [← Nat.blt_eq]; simp [h.2.1.1.1.1]
        omega
      · exact hm)

private theorem findMin_sound (N : ℕ) : ∀ ps m p, p ∈ ps → p < findMin N ps m → screenP N p = true
  | [], _, _, hp, _ => nomatch hp
  | q :: qs, m, p, hp, hlt => by
    simp only [findMin] at hlt
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hle := findMin_le N qs (if Nat.blt p m && !screenP N p then p else m)
      have hpm : p < (if Nat.blt p m && !screenP N p then p else m) := lt_of_lt_of_le hlt hle
      by_contra hs
      have hsf : screenP N p = false := Bool.eq_false_iff.mpr hs
      by_cases hltm : p < m
      · have hc : (Nat.blt p m && !screenP N p) = true := by simp [Nat.blt_eq, hltm, hsf]
        rw [if_pos hc] at hpm; omega
      · have hc : (Nat.blt p m && !screenP N p) = false := by simp [Nat.blt_eq, hltm]
        rw [if_neg (by simp [hc])] at hpm; omega
    · exact findMin_sound N qs _ p hmem hlt

theorem search_sound {Q : Finset ℕ} (R : Rules Q) (k : List ℕ → ℕ → Bool)
    (hk : ∀ X N, 4 ≤ N → Prefix Q X N → k X N = true → False)
    (fuel : ℕ) (X : List ℕ) (N : ℕ)
    (hN : 4 ≤ N) (h : Prefix Q X N) (valid : search k fuel X N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [search] at valid
  | succ fuel ih =>
    unfold search at valid
    dsimp only at valid
    split at valid
    · rename_i hkx; exact hk X N hN h hkx
    split at valid
    · rename_i hs
      have hsc : score X < 2 := by
        rw [Nat.blt_eq] at hs
        have hfe : (fun q => q % 3 == 2 || (q % 3 == 1 && q % 8 == 3 && Nat.ble 44 q)) =
            (fun q => q % 3 == 2 || (q % 3 == 1 && q % 8 == 3 && decide (44 ≤ q))) := by
          funext q; congr 2; rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
        simpa [score, hfe] using hs
      exact (Nat.not_lt_of_le (R.capacity X N h)) hsc
    split at valid
    · rename_i ho
      exact (Nat.not_le.mpr (R.excess X N h)) (Nat.ble_eq.mp ho)
    split at valid
    · rename_i hu
      exact R.deficit X N hN h (Nat.blt_eq.mp hu)
    set M := findMin N (raw N (budget X) (avail X)) (2 * N - 1)
    have hNM : N ≤ M := findMin_ge N _ _ (by omega)
    have hMhi : M ≤ 2 * N - 1 := findMin_le N _ _
    have hM : Prefix Q X M := ⟨h.1, fun p => by
      rw [h.2]; constructor
      · exact fun ⟨hq, hp⟩ => ⟨hq, hp.trans_le hNM⟩
      · rintro ⟨hq, hp⟩; refine ⟨hq, ?_⟩
        by_contra! hn
        have hr := R.scan X N hN h p hq hn (lt_of_lt_of_le hp hMhi)
        have hs := findMin_sound N _ _ p hr hp
        simp only [screenP, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq] at hs
        obtain ⟨h23, h137, h547⟩ := R.clean p hq
        rcases hs with (((h1 | h2) | h3) | h4) | h5
        · omega
        · omega
        · omega
        · omega
        · exact isComp_not_prime h5 (R.prime p hq)⟩
    split at valid
    · rename_i hlt
      split at valid
      · rename_i hu
        exact R.deficit X M (hN.trans hNM) hM (Nat.blt_eq.mp hu)
      · simp only [Bool.and_eq_true] at valid
        by_cases hm : M ∈ Q
        · apply ih (M :: X) (M + 1) (by omega)
            ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl M) ((hM.2 M).mp hx).2, hM.1⟩, fun q => ?_⟩
            valid.1
          simp only [List.mem_cons, hM.2]
          constructor
          · rintro (rfl | ⟨hq, lt⟩)
            · exact ⟨hm, by omega⟩
            · exact ⟨hq, by omega⟩
          · rintro ⟨hq, lt⟩
            by_cases he : q = M
            · exact Or.inl he
            · exact Or.inr ⟨hq, by omega⟩
        · apply ih X (M + 1) (by omega) ⟨hM.1, fun q => ?_⟩ valid.2
          rw [hM.2]
          constructor
          · rintro ⟨hq, lt⟩; exact ⟨hq, by omega⟩
          · rintro ⟨hq, lt⟩
            have : q ≠ M := fun e => hm (e ▸ hq)
            exact ⟨hq, by omega⟩
    · rename_i hge
      rw [Nat.blt_eq] at hge
      have hMeq : M = 2 * N - 1 := by omega
      exact ih X (2 * N - 1) (by omega) (hMeq ▸ hM) valid
end Search243

namespace Residual243
open Finset

/-- The prime-factor lemma from the upstream R1.H2.R1 reduction. -/
private theorem capacity_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

def openPrefix (X : Finset ℕ) : Finset ℕ :=
  X.filter (fun q => ∀ p ∈ X, ¬ q ∣ p+1)

/-- Every binary source either uses its own slot or has a unique charged prime
factor of its successor. Internal sources of residue one use an eligible open slot. -/
theorem capacity {a b : ℕ} {Q X R : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hX : X ⊆ Q)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p)) :
    R.card ≤ (∑ q ∈ Q \ X, (q+1).factorization 3) +
      ((openPrefix X).filter (fun q => q%3=2)).card +
      ((openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ 44≤p)).card := by
  classical
  let A := (Q \ X).filter (fun q => q%3=2)
  let B := (openPrefix X).filter (fun q => q%3=2)
  let C := (openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ 44≤p)
  have src (p) (hp : p ∈ R) : p ∈ Q ∧ ∀ r ∈ Q, ¬p ∣ r+1 :=
    seed hQ hE (hR p hp).1 (hR p hp).2.2.2.1 (hR p hp).2.1
  have assign (p) (hp : p ∈ R) : ∃ q ∈ A ∪ B ∪ C,
      q=p ∨ (q.Prime ∧ 5≤q ∧ q ∣ p+1) := by
    obtain ⟨prime,_,mod8,_,h44⟩ := hR p hp
    obtain ⟨pq,safe⟩ := src p hp
    have h3 : ¬3 ∣ p := by
      intro hd
      have he := (Nat.dvd_prime prime).mp hd
      omega
    by_cases px : p ∈ X
    · have po : p ∈ openPrefix X := mem_filter.mpr ⟨px,fun r hr => safe r (hX hr)⟩
      refine ⟨p,?_,Or.inl rfl⟩
      by_cases p2 : p%3=2
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨po,p2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨po,by omega,mod8,h44 (by omega)⟩)
    · by_cases p2 : p%3=2
      · exact ⟨p,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨pq,px⟩,p2⟩)),Or.inl rfl⟩
      · obtain ⟨q,hq,hd,hm⟩ := capacity_prime_mod3 ((p+1)/4) (by omega)
        have he : p+1=4*((p+1)/4) := by omega
        have h5 : 5≤q := by
          by_contra! h
          have := hq.two_le
          have eq : q=2 := by omega
          rw [eq] at hd
          omega
        have hd' : q ∣ p+1 := he ▸ dvd_mul_of_dvd_right hd 4
        obtain ⟨qq,unique⟩ := closure hQ hE q hq h5 p pq hd'
        refine ⟨q,mem_union_left _ ?_,Or.inr ⟨hq,h5,hd'⟩⟩
        by_cases qx : q ∈ X
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨qx,?_⟩,hm⟩)
          intro r hr dv
          exact px (unique r (hX hr) dv ▸ hr)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨qq,qx⟩,hm⟩)
  choose f hf hrole using assign
  let rep (p : ℕ) := if h : p ∈ R then f p h else p
  have inj : (R : Set ℕ).InjOn rep := by
    intro p hp r hr he
    change p ∈ R at hp
    change r ∈ R at hr
    simp only [rep,dif_pos hp,dif_pos hr] at he
    have h₁ := hrole p hp
    have h₂ := hrole r hr
    rw [← he] at h₂
    rcases h₁ with ep | ⟨hq,h5,hd⟩ <;> rcases h₂ with er | ⟨_,_,hd'⟩
    · exact ep.symm.trans er
    · exact False.elim ((src p hp).2 r (src r hr).1 (ep ▸ hd'))
    · exact False.elim ((src r hr).2 p (src p hp).1 (er ▸ hd))
    · exact ((closure hQ hE _ hq h5 p (src p hp).1 hd).2 r (src r hr).1 hd').symm
  have count := card_le_card_of_injOn (s := R) (t := A ∪ B ∪ C) rep
    (fun p hp => by simpa [rep,show p ∈ R from hp] using hf p hp) inj
  have charged : A.card ≤ ∑ q ∈ Q \ X, (q+1).factorization 3 := by
    calc A.card = ∑ _q ∈ A, 1 := by simp
         _ ≤ ∑ q ∈ A, (q+1).factorization 3 := by
           apply sum_le_sum
           intro q hq
           exact (by decide : Nat.Prime 3).factorization_pos_of_dvd (Nat.succ_ne_zero _)
             (by have := (mem_filter.mp hq).2; omega)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have u := card_union_le A B
  have v := card_union_le (A ∪ B) C
  change R.card ≤ _ + B.card + C.card
  omega

end Residual243

namespace FrontierTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end FrontierTail

namespace Search243
open Finset Residual243

theorem avail_eq_openPrefix (X : List ℕ) :
    (avail X).toFinset = openPrefix X.toFinset := by
  ext p
  simp [avail,openPrefix,Nat.dvd_iff_mod_eq_zero]

theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _

theorem score_eq (X : List ℕ) (hn : X.Nodup) :
    score X = budget X +
      ((openPrefix X.toFinset).filter (fun q => q%3=2)).card +
      ((openPrefix X.toFinset).filter (fun p => p%3=1 ∧ p%8=3 ∧ 44≤p)).card := by
  let f := fun q : ℕ => q%3==2 || (q%3==1 && q%8==3 && decide (44≤q))
  let A := (openPrefix X.toFinset).filter fun q => q%3=2
  let B := (openPrefix X.toFinset).filter fun p => p%3=1 ∧ p%8=3 ∧ 44≤p
  have union : ((avail X).filter f).toFinset = A ∪ B := by
    ext p
    simp [A,B,f,← avail_eq_openPrefix,Bool.and_eq_true,Bool.or_eq_true]
    tauto
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p ha hb
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2.1
    omega
  change budget X + ((avail X).filter f).length = budget X + A.card + B.card
  rw [← List.toFinset_card_of_nodup ((avail_nodup hn).filter _),union,card_union_of_disjoint dis]
  omega

theorem prefix_budget {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ledger : ∑ q ∈ Q, (q+1).factorization 3 = 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 = budget X := by
  let v (q : ℕ) := (q+1).factorization 3
  have cost_eq (q) (hq : q ∈ X.toFinset) : cost (q+1) = v q := by
    have hv : v q ≤ 3 := by
      rw [← ledger]
      exact Finset.single_le_sum (f:=v) (by simp) (hX hq)
    have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ v q := by
      rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
    have d1 := d 1
    have d2 := d 2
    have d3 := d 3
    norm_num at d1 d2 d3
    unfold cost
    split_ifs <;> omega
  have es : (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, v q := by
    rw [← List.sum_toFinset _ hn]
    exact sum_congr rfl cost_eq
  have total := Finset.sum_sdiff hX (f:=v)
  change _ = 3 - (X.map (fun q => cost (q+1))).sum
  rw [es]
  change (∑ q ∈ Q, v q) = 3 at ledger
  change (∑ q ∈ Q \ X.toFinset, v q) = _
  omega

theorem frontier_child {a b : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (hq : ∀ q ∈ Q, q.Prime) (hX : X.toFinset ⊆ Q)
    (hE : (2^a+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p))
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨cq,uniq⟩ := closure hq hE c hc hc5 p hpQ hd
  refine ⟨?_,fun r hr => uniq r (mem_sdiff.mp hr).1⟩
  by_cases cx : c ∈ X.toFinset
  · right
    rw [avail_eq_openPrefix]
    exact mem_filter.mpr ⟨cx,fun r hr hrD => hpX (uniq r (hX hr) hrD ▸ hr)⟩
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem shape_factors {a b N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (hE : (2^a+1)*(∏ q ∈ Q,(q+1))=2^b*243*(∏ q ∈ Q,q))
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => (Nat.not_lt_of_ge hl) ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := frontier_child hQ hX hE hc hc5 pn hd
  obtain ⟨cq,_⟩ := closure hQ hE c hc hc5 p hp hd
  have nc : c < N := by
    have hodd := (hQ p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · exact False.elim ((mem_sdiff.mp outside).2 (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := balance hQ c hc hc5 hE
  rw [if_pos cq] at hbal
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c := Finset.single_le_sum (f:=fun q : ℕ => (q+1).factorization c)
    (fun _ _ => Nat.zero_le _) hp
  have htotal : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by omega
  exact ⟨ch,le_antisymm (hs.trans htotal) hv⟩
end Search243

namespace Search243
open Finset

private theorem ratioSplit {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (prime : ∀ p ∈ Q, p.Prime)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (hp : Prefix Q X N) :
    128 * (1+1/(2:ℚ)^(b+7)) * (num X:ℚ) *
        (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) = 243 * (X.prod:ℚ) := by
  classical
  let T := Q \ X.toFinset
  let R := ∏ p ∈ T, (1+1/(p:ℚ))
  let D := ∏ p ∈ T, (p:ℚ)
  have sub : X.toFinset ⊆ Q := fun p h => ((hp.2 p).mp (List.mem_toFinset.mp h)).1
  have numX : (∏ p ∈ X.toFinset,(p+1)) = num X := List.prod_toFinset _ hp.1
  have denX : (∏ p ∈ X.toFinset,p) = X.prod := by
    simpa using (List.prod_toFinset (fun p : ℕ => p) hp.1)
  rw [← Finset.prod_sdiff (f:=fun p:ℕ => p+1) sub, ← Finset.prod_sdiff (f:=fun p:ℕ => p) sub,
      numX,denX] at hE
  have e : ((2:ℚ)^(b+7)+1)*((∏ p ∈ T, ((p:ℚ)+1))*(num X:ℚ)) =
      2^b*243*(D*(X.prod:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      T,D] using congrArg (Nat.cast : ℕ → ℚ) hE
  have dpos : 0 < D := Finset.prod_pos fun p hp => by
    exact_mod_cast (prime p (Finset.mem_sdiff.mp hp).1).pos
  have eqR : R*D = ∏ p ∈ T, ((p:ℚ)+1) := by
    dsimp [R,D]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h : 0 < (p:ℚ) := by exact_mod_cast (prime p (Finset.mem_sdiff.mp hp).1).pos
    field_simp
  rw [← eqR] at e
  have e' : ((2:ℚ)^(b+7)+1)*(num X:ℚ)*R = 2^b*243*(X.prod:ℚ) := by
    apply mul_right_cancel₀ dpos.ne'
    linear_combination e
  change 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ)*R = 243*(X.prod:ℚ)
  field_simp
  rw [pow_add] at e' ⊢
  norm_num at e' ⊢
  linear_combination 128*e'

theorem excessRule {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547}:Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (_hb : 64 ≤ b+7) (hp : Prefix Q X N) : 128*num X < 243*X.prod := by
  have eqn := ratioSplit (fun p h => (hQ p h).1) hE hp
  have pos : (0:ℚ) < num X := by
    apply Nat.cast_pos.mpr
    exact List.prod_pos fun n hn => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
      omega
  have oneR : (1:ℚ) ≤ ∏ p ∈ Q \ X.toFinset,(1+1/(p:ℚ)) :=
    Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have ltP : (128:ℚ)*(num X:ℚ) < 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ) := by
    have h : (0:ℚ) < 1/2^(b+7) := by positivity
    nlinarith [mul_pos h pos]
  have bound := ltP.trans_le (le_mul_of_one_le_right (by positivity) oneR)
  rw [eqn] at bound
  exact_mod_cast bound

theorem deficitRule {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547}:Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (hb : 64 ≤ b+7) (hp : Prefix Q X N)
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/((N:ℚ)-1))^((avail X).length+budget X) *
      (((N:ℚ)+1)/((N:ℚ)-3))) (hN : 4≤N) : ¬goodUpper X N := by
  intro hg
  let t := (avail X).length+budget X
  change 128*(2^64+1)*num X*(N+1)^(t+1) < 243*2^64*X.prod*(N-1)^t*(N-3) at hg
  have hc : (128:ℚ)*(2^64+1)*(num X:ℚ)*((N:ℚ)+1)^(t+1) <
      243*2^64*(X.prod:ℚ)*((N:ℚ)-1)^t*((N:ℚ)-3) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_sub (by omega : 1≤N), Nat.cast_sub (by omega : 3≤N),
      Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_lt (α:=ℚ)).mpr hg
  have hq : (4:ℚ) ≤ N := by exact_mod_cast hN
  have p1 : 0 < (N:ℚ)-1 := by linarith
  have p3 : 0 < (N:ℚ)-3 := by linarith
  have sharp : 128*(1+1/(2:ℚ)^64)*(num X:ℚ) *
      ((((N:ℚ)+1)/((N:ℚ)-1))^t*(((N:ℚ)+1)/((N:ℚ)-3))) < 243*(X.prod:ℚ) := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (2:ℚ)^64*((N:ℚ)-1)^t*((N:ℚ)-3) by positivity)).mp
    calc _ = (128:ℚ)*(2^64+1)*(num X:ℚ)*((N:ℚ)+1)^(t+1) := by
           rw [div_pow, pow_succ]
           field_simp
           <;> ring
         _ < _ := hc
         _ = _ := by ring
  have seed : 1/(2:ℚ)^(b+7) ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)
  have major : 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ) ≤ 128*(1+1/(2:ℚ)^64)*(num X:ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have rat := ratioSplit (fun p h => (hQ p h).1) hE hp
  have bound := mul_le_mul major tail
    (Finset.prod_nonneg fun p _ => show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity) (by positivity)
  exact (not_lt_of_ge (rat ▸ bound)) sharp

end Search243

namespace Search243
open Finset

theorem rulesBridge {Q R : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hb : 64 ≤ b+7) (ledger : ∑ p ∈ Q, (p+1).factorization 3 = 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p))
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^(b+7)+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p))
    (numR : 2≤R.card) : Rules Q := by
  classical
  have prime (q) (h : q∈Q) := (hQ q h).1
  have locus {X N} (h : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun q hq => ((h.2 q).mp (List.mem_toFinset.mp hq)).1
  have remaining {X N} (h : Prefix Q X N) := prefix_budget h.1 (locus h) ledger
  refine ⟨?_,prime,?_,?_,?_,?_,?_⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro q
    simp only [List.not_mem_nil,false_iff,not_and]
    intro hq
    obtain ⟨hp,avoid⟩ := hQ q hq
    simp only [mem_insert,mem_singleton,not_or] at avoid
    have h2 := avoid.1
    have h3 := avoid.2.1
    have odd := hp.eq_two_or_odd.resolve_left h2
    have := hp.two_le
    omega
  · intro p hp
    have h := (hQ p hp).2
    simp only [mem_insert,mem_singleton,not_or] at h
    exact h.2.2
  · intro X N h
    rw [score_eq _ h.1,← remaining h]
    exact numR.trans (Residual243.capacity prime (locus h) hE hR)
  · intro X N h
    exact excessRule hQ hE hb h
  · intro X N hN h
    have ht := FrontierTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) hN
      (fun q hq => prime q (mem_sdiff.mp hq).1)
      (fun q hq => by
        have ⟨hq,hn⟩ := mem_sdiff.mp hq
        by_contra! lt
        exact hn (List.mem_toFinset.mpr ((h.2 q).mpr ⟨hq,lt⟩)))
      (remaining h).le (fun c hc hc5 p hp => frontier_child prime (locus h) hE hc hc5 hp)
    rw [List.toFinset_card_of_nodup (avail_nodup h.1)] at ht
    exact deficitRule hQ hE hb h ht hN
  · intro X N hN h p hp hl hu
    apply shape (prime p hp) hl hN hu
    · rw [← remaining h]
      apply single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (by simp)
      exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((h.2 p).mp (List.mem_toFinset.mp hh)).2⟩
    · exact shape_factors prime h.2 hE hp hl hu hN

end Search243

namespace ResidualCyclo

theorem large_prime_divisor {a : ℕ} (hb : 64 ≤ a) (ha : Odd a)
    (hv : a.factorization 3 = 1) (h11 : ¬11 ∣ a) (h13 : ¬13 ∣ a)
    (h15 : ¬15 ∣ a) (h21 : ¬21 ∣ a) :
    ∃ l, l.Prime ∧ 17 ≤ l ∧ l ∣ a/3 := by
  have h3 : 3 ∣ a := Nat.dvd_of_factorization_pos (p := 3) (by omega)
  have h9 : ¬9 ∣ a := by
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (show a ≠ 0 by omega)).mp
      (show 3^2 ∣ a from h)
    omega
  let l := (a/3).minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hd : l ∣ a/3 := Nat.minFac_dvd _
  have hda : l ∣ a := hd.trans (Nat.div_dvd_of_dvd h3)
  refine ⟨l,hl,?_,hd⟩
  by_contra! h
  have small : ∀ j : Fin 17, j.val.Prime →
      j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 := by decide
  have alt := small ⟨l,h⟩ hl
  change l=2 ∨ l=3 ∨ l=5 ∨ l=7 ∨ l=11 ∨ l=13 at alt
  obtain ⟨k,hk⟩ := ha
  rcases alt with he|he|he|he|he|he <;> rw [he] at hda hd <;> omega

theorem roots_of_exclusions {a : ℕ} (hb : 64 ≤ a) (ha : Odd a)
    (hv : a.factorization 3 = 1) (h11 : ¬11 ∣ a) (h13 : ¬13 ∣ a)
    (h15 : ¬15 ∣ a) (h21 : ¬21 ∣ a) :
    ∃ R : Finset ℕ, R.card = 2 ∧ ∀ p ∈ R,
      p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p) := by
  obtain ⟨l,hl,h17,hla⟩ := large_prime_divisor hb ha hv h11 h13 h15 h21
  have h3 : 3 ∣ a := Nat.dvd_of_factorization_pos (p := 3) (by omega)
  have h9 : ¬9 ∣ a := by
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (show a ≠ 0 by omega)).mp
      (show 3^2 ∣ a from h)
    omega
  have h7 : ¬7 ∣ a := by omega
  obtain ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,hpr,hpd,hrd⟩ := two_roots hl h17 ha h3 hla
  refine ⟨{p,r},by simp [hpr],?_⟩
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact ⟨hp,hpd,hp8,by omega,fun h => root_size hp hp8 h hpd h9 h7⟩
  · exact ⟨hr,hrd,hr8,by omega,fun h => root_size hr hr8 h hrd h9 h7⟩

end ResidualCyclo

namespace ResidualCyclo

theorem roots_from_balance {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hb : 64 ≤ b+7) (ha : Odd (b+7)) (hv : (b+7).factorization 3 = 1)
    (ledger : ∑ p ∈ Q, (p+1).factorization 3 = 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p)) :
    ∃ R : Finset ℕ, R.card = 2 ∧ ∀ p ∈ R, p.Prime ∧ p ∣ 2^(b+7)+1 ∧
      p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p) := by
  have hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4 := by omega
  obtain ⟨h11,h13⟩ := Residual243.exclude_eleven_thirteen hQ ha hfour hE
  have h15 := Residual243.exclude_fifteen hQ ha ledger.le hE
  have h21 := Residual243.exclude_twentyone (fun p hp => (hQ p hp).1) ha ledger.le hE
  exact roots_of_exclusions hb ha hv h11 h13 h15 h21

end ResidualCyclo

namespace Search243
private def f0 : List (List ℕ × ℕ) := [([823,127,103,73,47,37,31,19,13,11,7,5], 824), ([2683,823,191,127,103,73,61,37,31,19,13,11,7,5], 2684), ([13,7,5], 14), ([127,103,73,61,37,31,19,13,11,7,5], 384), ([191,127,103,73,61,37,31,19,13,11,7,5], 824), ([47,31,19,13,11,7,5], 48), ([383,127,103,73,61,37,31,19,13,11,7,5], 488), ([74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 131072)]
private def f1 : List (List ℕ × ℕ) := [([13,11,7,5], 20), ([11,7,5], 14), ([31,19,13,11,7,5], 48), ([823,191,127,103,73,61,37,31,19,13,11,7,5], 2684), ([61,47,37,31,19,13,11,7,5], 74), ([19,13,11,7,5], 32), ([103,73,61,37,31,19,13,11,7,5], 128), ([], 6)]
private def f2 : List (List ℕ × ℕ) := [([127,103,73,47,37,31,19,13,11,7,5], 824), ([249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 249728), ([61,37,31,19,13,11,7,5], 74), ([73,61,47,37,31,19,13,11,7,5], 74), ([1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 131072), ([7,5], 14), ([131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 249728), ([73,47,37,31,19,13,11,7,5], 104), ([5], 8)]
private def f3 : List (List ℕ × ℕ) := [([487,383,127,103,73,61,37,31,19,13,11,7,5], 488), ([85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 85844), ([131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 131072), ([37,31,19,13,11,7,5], 62), ([73,61,37,31,19,13,11,7,5], 104), ([120157,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 120158), ([85843,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5], 85844), ([47,37,31,19,13,11,7,5], 74), ([103,73,47,37,31,19,13,11,7,5], 128)]
private def front : List (List ℕ × ℕ) := f0 ++ f1 ++ f2 ++ f3

private theorem ok0 : ∀ i : Fin 8, search (fun _ _ => false) 23 (f0[i.1]'i.2).1 (f0[i.1]'i.2).2 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem ok1 : ∀ i : Fin 8, search (fun _ _ => false) 23 (f1[i.1]'i.2).1 (f1[i.1]'i.2).2 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem ok2 : ∀ i : Fin 9, search (fun _ _ => false) 23 (f2[i.1]'i.2).1 (f2[i.1]'i.2).2 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem ok3 : ∀ i : Fin 9, search (fun _ _ => false) 23 (f3[i.1]'i.2).1 (f3[i.1]'i.2).2 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem top_ok : search (fun X N => front.any (· == (X, N))) 40 [] 5 = true := by decide +kernel

private theorem mem_of_fin {L : List (List ℕ × ℕ)}
    (h : ∀ i : Fin L.length, search (fun _ _ => false) 23 (L[i.1]'i.2).1 (L[i.1]'i.2).2 = true)
    {p} (hp : p ∈ L) : search (fun _ _ => false) 23 p.1 p.2 = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact h ⟨i, hi⟩

theorem refute {Q : Finset ℕ} (R : Rules Q) : False :=
  search_sound R (fun X N => front.any (· == (X, N))) (fun X N hN h hmem => by
    simp only [List.any_eq_true, beq_iff_eq] at hmem
    obtain ⟨p, hp, heq⟩ := hmem
    rw [heq] at hp
    have hs : search (fun _ _ => false) 23 X N = true := by
      simp only [front, List.mem_append] at hp
      rcases hp with ((h0 | h1) | h2) | h3
      · exact mem_of_fin (L := f0) ok0 h0
      · exact mem_of_fin (L := f1) ok1 h1
      · exact mem_of_fin (L := f2) ok2 h2
      · exact mem_of_fin (L := f3) ok3 h3
    exact search_sound R (fun _ _ => false) (fun _ _ _ _ hc => by contradiction) 23 X N hN h hs)
    40 [] 5 (by decide) R.start top_ok
end Search243

namespace Residual243
/-- No finite exception survives below 64. In both remaining cases two
different successors would have to supply the same prime 11. -/
theorem never_one_three {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (hv : (b+7).factorization 3=1)
    (ledger : ∑ p∈Q,(p+1).factorization 3=3)
    (E : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : False := by
  have prime (p) (h : p∈Q) := (hQ p h).1
  by_cases large : 64≤b+7
  · obtain ⟨R,hcard,hR⟩ := ResidualCyclo.roots_from_balance hQ large ha hv ledger E
    have rules := Search243.rulesBridge hQ large ledger E hR hcard.symm.le
    exact Search243.refute rules
  have h15 := exclude_fifteen hQ ha ledger.le E
  have h21 := exclude_twentyone prime ha ledger.le E
  obtain ⟨h11,h13⟩ := exclude_eleven_thirteen hQ ha (by omega) E
  have vpos : 3∣b+7 := Nat.dvd_of_factorization_pos (by omega : (b+7).factorization 3 ≠ 0)
  have no9 : ¬9∣b+7 := fun h => by
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : b+7≠0)).mp (show 3^2∣b+7 from h)
    omega
  have fail {p q : ℕ} (pm : p∈Q) (qm : q∈Q) (ne : p≠q) (pd : 11∣p+1) (qd : 11∣q+1) : False :=
    ne ((closure prime E 11 (by decide) (by decide) q qm qd).2 p pm pd)
  have seedAt (p) (hp : Nat.Prime p) (lo : 5≤p) (div : p∣2^(b+7)+1) := (seed prime E hp lo div).1
  have choices : ∀ i : Fin 64, 7 ≤ i.val → i.val % 2 = 1 → 3 ∣ i.val →
      ¬9∣i.val → ¬15∣i.val → ¬21∣i.val → ¬11∣i.val → ¬13∣i.val → i.val=51 ∨ i.val=57 := by decide
  have choice := choices ⟨b+7,by omega⟩ (by simp) (Nat.odd_iff.mp ha) vpos no9 h15 h21 h11 h13
  change b+7=51 ∨ b+7=57 at choice
  rcases choice with eq|eq
  · have p := seedAt 307 (by norm_num) (by decide) (by rw [eq];decide)
    have q := seedAt 43691 (by norm_num) (by decide) (by rw [eq];decide)
    exact fail p q (by decide) (by decide) (by decide)
  · have p := seedAt 571 (by norm_num) (by decide) (by rw [eq];decide)
    have r := seedAt 174763 (by norm_num) (by decide) (by rw [eq];decide)
    have q := (closure prime E 43691 (by norm_num) (by decide) 174763 r (by decide)).1
    exact fail p q (by decide) (by decide) (by decide)
end Residual243
theorem OMAParent.parentSolution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0,?_⟩
  intro Q hQ b ho hv ledger hE
  exact (Residual243.never_one_three hQ ho hv ledger hE).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  obtain ⟨B, hB⟩ := OMAParent.parentSolution
  refine ⟨B, fun Q hQ => ?_⟩
  have h := hB Q hQ
  first
    | (intro b h1 h2 h3 h4 _; exact h h1 h2 h3 h4)
    | (dsimp only at h ⊢; intro h1 h2 h3 h4 _; exact h h1 h2 h3 h4)
