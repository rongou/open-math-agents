/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit a1aa77b9b8091bb47077b66810bfa86e8cf0db2f).
Proof from @Jakeybakeypants (PR #107232, commit 08dde71b55a5765d07cf59adbc64795ef6d5cb26).
Source: https://github.com/lefttosolve2/open-math-agents/blob/08dde71b55a5765d07cf59adbc64795ef6d5cb26/proofs/oeis-a280693.lean
Changes: added source attribution and normalized line endings, and removed an unused simp argument.
-/

import OMAStatements.S_oeis_a280693

-- Credit: @Jakeybakeypants

namespace OEISA280693Proof

open OMA.S_oeis_a280693 Finset

/-! ### Section 1: Basic properties of `nextPrime`, `S`, `idx`, and `B` -/

private lemma nextPrime_prime (p : ℕ) : (nextPrime p).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma lt_nextPrime {p : ℕ} (hp : p.Prime) : p < nextPrime p := by
  unfold nextPrime
  have hcnt : Nat.count Nat.Prime p < Nat.primeCounting p := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hp]
    omega
  calc p = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := (Nat.nth_count hp).symm
    _ < Nat.nth Nat.Prime (Nat.primeCounting p) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime hcnt

private lemma nextPrime_le_of_lt {p r : ℕ} (hr : r.Prime) (hpr : p < r) :
    nextPrime p ≤ r := by
  unfold nextPrime
  have hcnt : Nat.primeCounting p ≤ Nat.count Nat.Prime r := by
    rw [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_monotone Nat.Prime (by omega)
  calc Nat.nth Nat.Prime (Nat.primeCounting p)
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hcnt
    _ = r := Nat.nth_count hr

private lemma nextPrime_two : nextPrime 2 = 3 := by
  have hp3 : Nat.Prime 3 := by decide
  have h1 : 2 < nextPrime 2 := lt_nextPrime Nat.prime_two
  have h2 : nextPrime 2 ≤ 3 := nextPrime_le_of_lt hp3 (by decide)
  omega

private lemma S_pos (n : ℕ) : 0 < S n := by
  unfold S
  rw [Finsupp.prod]
  exact Finset.prod_pos fun p _ => pow_pos (nextPrime_prime p).pos _

private lemma S_one : S 1 = 1 := by
  simp [S]

private lemma S_prime {p : ℕ} (hp : p.Prime) : S p = nextPrime p := by
  simp [S, hp.factorization]

private lemma S_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : S (a * b) = S a * S b := by
  unfold S
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma le_S {n : ℕ} (hn : 1 ≤ n) : n ≤ S n := by
  have hfac : n.factorization.prod (· ^ ·) = n := Nat.prod_factorization_pow_eq_self (by omega)
  conv_lhs => rw [← hfac]
  unfold S
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  exact Nat.pow_le_pow_left (lt_nextPrime hpp).le _

private lemma S_odd (n : ℕ) : Odd (S n) := by
  unfold S
  rw [Finsupp.prod]
  refine Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  have hq : (nextPrime p).Prime := nextPrime_prime p
  have hq2 : 2 < nextPrime p := lt_of_le_of_lt hpp.two_le (lt_nextPrime hpp)
  have hq_odd : Odd (nextPrime p) := hq.odd_of_ne_two (by omega)
  exact hq_odd.pow

private lemma infinite_minFac_eq {q : ℕ} (hq : q.Prime) :
    Set.Infinite {k : ℕ | 2 ≤ k ∧ k.minFac = q} := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => q ^ (t + 1)) ?_ ?_
  · intro a b hab
    have := Nat.pow_right_injective hq.two_le hab
    omega
  · intro t
    have hge2 : 2 ≤ q ^ (t + 1) := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
    refine ⟨hge2, ?_⟩
    have hmf_p : (q ^ (t + 1)).minFac.Prime := Nat.minFac_prime (by omega)
    have hle : (q ^ (t + 1)).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_pow_self q (by omega))
    have hd : (q ^ (t + 1)).minFac ∣ q := hmf_p.dvd_of_dvd_pow (Nat.minFac_dvd _)
    have hge : q ≤ (q ^ (t + 1)).minFac :=
      (hq.eq_one_or_self_of_dvd _ hd).resolve_left hmf_p.ne_one |>.ge
    omega

private lemma B_mem {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ B n ∧ (B n).minFac = nextPrime n.minFac := by
  unfold B
  rw [if_neg (by omega)]
  exact Nat.nth_mem_of_infinite (infinite_minFac_eq (nextPrime_prime n.minFac)) _

private lemma B_odd {n : ℕ} (hn : 2 ≤ n) : Odd (B n) := by
  obtain ⟨h2, hmf⟩ := B_mem hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 : 2 < nextPrime n.minFac := lt_of_le_of_lt hp.two_le (lt_nextPrime hp)
  rw [Nat.odd_iff]
  by_contra h
  have h2dvd : 2 ∣ B n := by omega
  have hle : (B n).minFac ≤ 2 := Nat.minFac_le_of_dvd (by decide) h2dvd
  omega

/-! ### Section 2: Rough numbers `Rough` and `Phi` -/

private def Rough (r x : ℕ) : Prop := x = 1 ∨ r ≤ x.minFac

private instance (r x : ℕ) : Decidable (Rough r x) := by
  unfold Rough; infer_instance

private def Phi (r N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun x => Rough r x)).card

private lemma rough_iff_forall_prime {r x : ℕ} (hx : 1 ≤ x) :
    Rough r x ↔ ∀ s : ℕ, s.Prime → s ∣ x → r ≤ s := by
  constructor
  · rintro (rfl | hle) s hs hsd
    · exact absurd (Nat.le_of_dvd one_pos hsd) (by have := hs.two_le; omega)
    · exact le_trans hle (Nat.minFac_le_of_dvd hs.two_le hsd)
  · intro h
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · right
      exact h x.minFac (Nat.minFac_prime hx1) (Nat.minFac_dvd x)

private lemma rough_nextPrime_iff {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    Rough (nextPrime p) x ↔ Rough p x ∧ ¬ p ∣ x := by
  rw [rough_iff_forall_prime hx, rough_iff_forall_prime hx]
  constructor
  · intro h
    refine ⟨fun s hs hsd => le_trans (lt_nextPrime hp).le (h s hs hsd), fun hpd => ?_⟩
    have := h p hp hpd
    have := lt_nextPrime hp
    omega
  · rintro ⟨h1, hnd⟩ s hs hsd
    have hps : p ≤ s := h1 s hs hsd
    have hne : p ≠ s := fun heq => hnd (heq ▸ hsd)
    exact nextPrime_le_of_lt hs (by omega)

private lemma minFac_mul_eq {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hr : Rough p x) :
    (p * x).minFac = p := by
  have hpx1 : p * x ≠ 1 := by
    have := hp.two_le; nlinarith
  have hmf_p : (p * x).minFac.Prime := Nat.minFac_prime hpx1
  have hle : (p * x).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p x)
  have hge : p ≤ (p * x).minFac := by
    have hd : (p * x).minFac ∣ p * x := Nat.minFac_dvd (p * x)
    rcases hmf_p.dvd_mul.mp hd with hdp | hdx
    · exact (hp.eq_one_or_self_of_dvd _ hdp).resolve_left hmf_p.ne_one |>.ge
    · exact (rough_iff_forall_prime hx).mp hr _ hmf_p hdx
  omega

private lemma card_minFac_eq_phi {p m : ℕ} (hp : p.Prime) :
    ((Finset.Icc 2 (p * m)).filter (fun k => k.minFac = p)).card = Phi p m := by
  unfold Phi
  refine Finset.card_bij (fun k _ => k / p) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨hk2, hkm⟩, hmf⟩ := hk
    have hpk : p ∣ k := hmf ▸ Nat.minFac_dvd k
    have hkp1 : 1 ≤ k / p := by
      rcases hpk with ⟨t, rfl⟩
      have ht : 1 ≤ t := by
        by_contra h0; push Not at h0; interval_cases t; omega
      rw [Nat.mul_div_cancel_left t hp.pos]; exact ht
    have hkpm : k / p ≤ m := Nat.div_le_of_le_mul (by linarith)
    refine ⟨⟨hkp1, hkpm⟩, (rough_iff_forall_prime hkp1).mpr fun s hs hsd => ?_⟩
    have hsk : s ∣ k := dvd_trans hsd (Nat.div_dvd_of_dvd hpk)
    exact hmf ▸ Nat.minFac_le_of_dvd hs.two_le hsk
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [mem_filter] at hk₁ hk₂
    have h1 : p ∣ k₁ := hk₁.2 ▸ Nat.minFac_dvd k₁
    have h2 : p ∣ k₂ := hk₂.2 ▸ Nat.minFac_dvd k₂
    calc k₁ = p * (k₁ / p) := (Nat.mul_div_cancel' h1).symm
      _ = p * (k₂ / p) := by rw [heq]
      _ = k₂ := Nat.mul_div_cancel' h2
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨hx1, hxm⟩, hrx⟩ := hx
    refine ⟨p * x, ?_, Nat.mul_div_cancel_left x hp.pos⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, Nat.mul_le_mul_left p hxm⟩, minFac_mul_eq hp hx1 hrx⟩
    have := hp.two_le; nlinarith

private lemma idx_eq_phi {n : ℕ} (hn : 2 ≤ n) :
    idx n = Phi n.minFac (n / n.minFac) := by
  unfold idx
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have heq : ((Finset.Icc 2 n).filter (fun k => k.minFac = n.minFac)).card =
      ((Finset.Icc 2 (n.minFac * (n / n.minFac))).filter (fun k => k.minFac = n.minFac)).card := by
    rw [hmul]
  rw [heq]
  exact card_minFac_eq_phi hp

private lemma phi_pos {r m : ℕ} (hm : 1 ≤ m) : 1 ≤ Phi r m := by
  unfold Phi
  exact Finset.card_pos.mpr ⟨1, by simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, hm⟩, Or.inl rfl⟩⟩

private lemma phi_mono {r a b : ℕ} (hab : a ≤ b) : Phi r a ≤ Phi r b := by
  unfold Phi
  exact Finset.card_le_card fun x hx => by
    simp only [mem_filter, mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.trans hab⟩, hx.2⟩

private lemma phi_split {p m : ℕ} (hp : p.Prime) :
    Phi p m = Phi (nextPrime p) m + Phi p (m / p) := by
  unfold Phi
  have hpart : ((Finset.Icc 1 m).filter (fun x => Rough p x)).card =
      (((Finset.Icc 1 m).filter (fun x => Rough p x)).filter (fun x => ¬ p ∣ x)).card +
      (((Finset.Icc 1 m).filter (fun x => Rough p x)).filter (fun x => p ∣ x)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2; exact hx1.2 hx2.2
  rw [hpart]
  congr 1
  · congr 1; ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hx, hr⟩, hnd⟩
      exact ⟨hx, (rough_nextPrime_iff hp hx.1).mpr ⟨hr, hnd⟩⟩
    · rintro ⟨hx, hr⟩
      have h := (rough_nextPrime_iff hp hx.1).mp hr
      exact ⟨⟨hx, h.1⟩, h.2⟩
  · refine Finset.card_bij (fun x _ => x / p) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx ⊢
      obtain ⟨⟨⟨hx1, hxm⟩, hrx⟩, hpx⟩ := hx
      have hxp1 : 1 ≤ x / p := by
        rcases hpx with ⟨t, rfl⟩
        have ht : 1 ≤ t := by
          by_contra h0; push Not at h0; interval_cases t; omega
        rw [Nat.mul_div_cancel_left t hp.pos]; exact ht
      refine ⟨⟨hxp1, Nat.div_le_div_right hxm⟩, (rough_iff_forall_prime hxp1).mpr fun s hs hsd => ?_⟩
      exact (rough_iff_forall_prime hx1).mp hrx s hs (dvd_trans hsd (Nat.div_dvd_of_dvd hpx))
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_filter] at hx₁ hx₂
      calc x₁ = p * (x₁ / p) := (Nat.mul_div_cancel' hx₁.2).symm
        _ = p * (x₂ / p) := by rw [heq]
        _ = x₂ := Nat.mul_div_cancel' hx₂.2
    · intro y hy
      simp only [mem_filter, mem_Icc] at hy
      obtain ⟨⟨hy1, hym⟩, hry⟩ := hy
      refine ⟨p * y, ?_, Nat.mul_div_cancel_left y hp.pos⟩
      simp only [mem_filter, mem_Icc]
      have hpy_le : p * y ≤ m := by
        calc p * y ≤ p * (m / p) := Nat.mul_le_mul_left p hym
          _ ≤ m := Nat.mul_div_le m p
      have hpy1 : 1 ≤ p * y := by have := hp.two_le; nlinarith
      refine ⟨⟨⟨hpy1, hpy_le⟩, ?_⟩, dvd_mul_right p y⟩
      rw [rough_iff_forall_prime hpy1]
      intro s hs hsd
      rcases hs.dvd_mul.mp hsd with hsp | hsy
      · exact (hp.eq_one_or_self_of_dvd s hsp).resolve_left hs.ne_one |>.ge
      · exact (rough_iff_forall_prime hy1).mp hry s hs hsy

private lemma phi_sub_ge_primes_Ioc {p m N : ℕ} (hpm : p ≤ m) (hmN : m ≤ N) :
    Phi (nextPrime p) m + ((Finset.Ioc m N).filter Nat.Prime).card ≤ Phi (nextPrime p) N := by
  unfold Phi
  have hsub : (Finset.Icc 1 m).filter (fun x => Rough (nextPrime p) x) ∪
      (Finset.Ioc m N).filter Nat.Prime ⊆
      (Finset.Icc 1 N).filter (fun x => Rough (nextPrime p) x) := by
    intro x hx
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc] at hx ⊢
    rcases hx with ⟨⟨hx1, hxm⟩, hr⟩ | ⟨⟨hmx, hxN⟩, hxp⟩
    · exact ⟨⟨hx1, hxm.trans hmN⟩, hr⟩
    · refine ⟨⟨by omega, hxN⟩, Or.inr ?_⟩
      rw [hxp.minFac_eq]
      exact nextPrime_le_of_lt hxp (by omega)
  have hdisj : Disjoint ((Finset.Icc 1 m).filter (fun x => Rough (nextPrime p) x))
      ((Finset.Ioc m N).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_Icc, mem_Ioc] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-! ### Section 3: Periodicity and coprime-block bounds -/

private lemma coprime_mod_iff (x d : ℕ) : d.Coprime (x % d) ↔ x.Coprime d := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm d (x % d), ← Nat.gcd_rec, Nat.gcd_comm]

private lemma card_coprime_block (a d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc (a * d + 1) ((a + 1) * d)).filter (fun x => x.Coprime d)).card = Nat.totient d := by
  rw [Nat.totient]
  refine Finset.card_bij (fun x _ => x % d) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_Icc, mem_range] at hx ⊢
    exact ⟨Nat.mod_lt x hd, (coprime_mod_iff x d).mpr hx.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_filter, mem_Icc] at hx₁ hx₂
    by_cases hm1 : x₁ % d = 0
    · have hm2 : x₂ % d = 0 := heq ▸ hm1
      have h1 : x₁ = (a + 1) * d := by
        have hdiv : x₁ = d * (x₁ / d) := by have := Nat.div_add_mod x₁ d; omega
        have hq : x₁ / d = a + 1 := by
          have : a * d < d * (x₁ / d) := by omega
          have : d * (x₁ / d) ≤ (a + 1) * d := by omega
          nlinarith
        nlinarith
      have h2 : x₂ = (a + 1) * d := by
        have hdiv : x₂ = d * (x₂ / d) := by have := Nat.div_add_mod x₂ d; omega
        have hq : x₂ / d = a + 1 := by
          have : a * d < d * (x₂ / d) := by omega
          have : d * (x₂ / d) ≤ (a + 1) * d := by omega
          nlinarith
        nlinarith
      omega
    · have hlt1 : x₁ < (a + 1) * d := by
        by_contra h
        have h1 : x₁ = (a + 1) * d := by omega
        have : x₁ % d = 0 := by rw [h1]; exact Nat.mul_mod_left (a + 1) d
        exact hm1 this
      have hlt2 : x₂ < (a + 1) * d := by
        by_contra h
        have h2 : x₂ = (a + 1) * d := by omega
        have : x₂ % d = 0 := by rw [h2]; exact Nat.mul_mod_left (a + 1) d
        omega
      have hdiv1 : x₁ / d = a := by
        by_contra hne
        have hlo := hx₁.1.1
        have hdm := Nat.div_add_mod x₁ d
        have hml := Nat.mod_lt x₁ hd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (x₁ / d + 1) * d ≤ a * d := Nat.mul_le_mul_right d hlt
          have h2 : (x₁ / d + 1) * d = d * (x₁ / d) + d := by ring
          omega
        · have h1 : (a + 1) * d ≤ (x₁ / d) * d := Nat.mul_le_mul_right d hgt
          have h2 : (x₁ / d) * d = d * (x₁ / d) := mul_comm _ _
          omega
      have hdiv2 : x₂ / d = a := by
        by_contra hne
        have hlo := hx₂.1.1
        have hdm := Nat.div_add_mod x₂ d
        have hml := Nat.mod_lt x₂ hd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (x₂ / d + 1) * d ≤ a * d := Nat.mul_le_mul_right d hlt
          have h2 : (x₂ / d + 1) * d = d * (x₂ / d) + d := by ring
          omega
        · have h1 : (a + 1) * d ≤ (x₂ / d) * d := Nat.mul_le_mul_right d hgt
          have h2 : (x₂ / d) * d = d * (x₂ / d) := mul_comm _ _
          omega
      rw [← Nat.div_add_mod x₁ d, ← Nat.div_add_mod x₂ d, hdiv1, hdiv2, heq]
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨(a + 1) * d, ?_, Nat.mul_mod_left (a + 1) d⟩
      simp only [mem_filter, mem_Icc]
      have hd1 : d = 1 := by simpa using hr.2
      subst hd1
      exact ⟨⟨by omega, by omega⟩, by simp⟩
    · have hmod : (a * d + r) % d = r := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]
      refine ⟨a * d + r, ?_, hmod⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by nlinarith⟩, (coprime_mod_iff (a * d + r) d).mp (by rw [hmod]; exact hr.2)⟩

private lemma card_coprime_mul (a d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 (a * d)).filter (fun x => x.Coprime d)).card = a * Nat.totient d := by
  induction a with
  | zero => simp
  | succ k ih =>
    have hpart : Finset.Icc 1 ((k + 1) * d) =
        Finset.Icc 1 (k * d) ∪ Finset.Icc (k * d + 1) ((k + 1) * d) := by
      have hmul : (k + 1) * d = k * d + d := by ring
      ext x; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (k * d)) (Finset.Icc (k * d + 1) ((k + 1) * d)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2; omega
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj),
      ih, card_coprime_block k d hd, add_mul, one_mul]

private lemma primorial_eq_mul_pred {p : ℕ} (hp : p.Prime) :
    primorial p = p * primorial (p - 1) := by
  unfold primorial
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [hp1, Finset.range_add_one, Finset.filter_insert, if_pos hp,
    Finset.prod_insert (by simp)]

private lemma coprime_primorial_iff_rough_next {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    x.Coprime (primorial p) ↔ Rough (nextPrime p) x := by
  rw [rough_iff_forall_prime hx]
  constructor
  · intro hcop s hs hsd
    by_contra hlt
    push Not at hlt
    have hsp : s ≤ p := by
      by_contra hgt
      push Not at hgt
      exact absurd (nextPrime_le_of_lt hs hgt) (not_le.mpr hlt)
    have hmem : s ∈ (Finset.range (p + 1)).filter Nat.Prime := by
      simp [Nat.lt_succ_iff.mpr hsp, hs]
    have hsdP : s ∣ primorial p := Finset.dvd_prod_of_mem _ hmem
    exact hs.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hsd hsdP)
  · intro h
    by_contra hnc
    have hg1 : Nat.gcd x (primorial p) ≠ 1 := hnc
    set s := (Nat.gcd x (primorial p)).minFac
    have hs : s.Prime := Nat.minFac_prime hg1
    have hsg : s ∣ Nat.gcd x (primorial p) := Nat.minFac_dvd _
    have hsx : s ∣ x := dvd_trans hsg (Nat.gcd_dvd_left _ _)
    have hsP : s ∣ primorial p := dvd_trans hsg (Nat.gcd_dvd_right _ _)
    unfold primorial at hsP
    obtain ⟨r, hr_mem, hsr⟩ := hs.prime.dvd_finsetProd_iff _ |>.mp hsP
    simp only [mem_filter, mem_range] at hr_mem
    have heq : s = r := (hr_mem.2.eq_one_or_self_of_dvd s hsr).resolve_left hs.ne_one
    have hge : nextPrime p ≤ s := h s hs hsx
    have hlt : p < nextPrime p := lt_nextPrime hp
    omega

private lemma coprime_primorial_pred_iff_rough {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    x.Coprime (primorial (p - 1)) ↔ Rough p x := by
  rw [rough_iff_forall_prime hx]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  constructor
  · intro hcop s hs hsd
    by_contra hlt
    push Not at hlt
    have hmem : s ∈ (Finset.range (p - 1 + 1)).filter Nat.Prime := by
      rw [hp1]; simp [hlt, hs]
    have hsdP : s ∣ primorial (p - 1) := Finset.dvd_prod_of_mem _ hmem
    exact hs.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hsd hsdP)
  · intro h
    by_contra hnc
    set s := (Nat.gcd x (primorial (p - 1))).minFac
    have hs : s.Prime := Nat.minFac_prime hnc
    have hsg : s ∣ Nat.gcd x (primorial (p - 1)) := Nat.minFac_dvd _
    have hsx : s ∣ x := dvd_trans hsg (Nat.gcd_dvd_left _ _)
    have hsP : s ∣ primorial (p - 1) := dvd_trans hsg (Nat.gcd_dvd_right _ _)
    unfold primorial at hsP
    obtain ⟨r, hr_mem, hsr⟩ := hs.prime.dvd_finsetProd_iff _ |>.mp hsP
    simp only [mem_filter, mem_range, hp1] at hr_mem
    have heq : s = r := (hr_mem.2.eq_one_or_self_of_dvd s hsr).resolve_left hs.ne_one
    have hge : p ≤ s := h s hs hsx
    omega

private lemma phi_ge_of_ge_primorial {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : primorial p ≤ m) :
    Phi p m ≤ Phi (nextPrime p) (3 * m - 1) := by
  set P := primorial p
  set P₀ := primorial (p - 1)
  have hP_eq : P = p * P₀ := primorial_eq_mul_pred hp
  have hP_pos : 1 ≤ P := primorial_pos p
  have hP0_pos : 1 ≤ P₀ := primorial_pos (p - 1)
  have hP2 : 2 ≤ P := by
    have : 2 ≤ p := hp.two_le
    nlinarith
  set k := m / P
  have hk1 : 1 ≤ k := Nat.div_pos hm hP_pos
  have hm_lt : m ≤ (k + 1) * P := by
    have hdm : P * k + m % P = m := Nat.div_add_mod m P
    have hml : m % P < P := Nat.mod_lt m hP_pos
    nlinarith
  have h3m_ge : 3 * k * P - 1 ≤ 3 * m - 1 := by
    have hkp : k * P ≤ m := Nat.div_mul_le_self m P
    have h3 : 3 * k * P = 3 * (k * P) := by ring
    omega
  have hcop_pP0 : p.Coprime P₀ := by
    rw [coprime_primorial_pred_iff_rough hp hp.pos]
    exact Or.inr hp.minFac_eq.ge
  have htot : Nat.totient P = (p - 1) * Nat.totient P₀ := by
    rw [hP_eq, Nat.totient_mul hcop_pP0, Nat.totient_prime hp]
  have hPhi_p : Phi p ((k + 1) * P) = (k + 1) * p * Nat.totient P₀ := by
    unfold Phi
    have hfilt : (Finset.Icc 1 ((k + 1) * P)).filter (fun x => Rough p x) =
        (Finset.Icc 1 ((k + 1) * p * P₀)).filter (fun x => x.Coprime P₀) := by
      rw [hP_eq, ← mul_assoc]
      ext x; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨hx, hr⟩ => ⟨hx, (coprime_primorial_pred_iff_rough hp hx.1).mpr hr⟩,
        fun ⟨hx, hc⟩ => ⟨hx, (coprime_primorial_pred_iff_rough hp hx.1).mp hc⟩⟩
    rw [hfilt, card_coprime_mul ((k + 1) * p) P₀ hP0_pos]
  have hPhi_q : Phi (nextPrime p) (3 * k * P - 1) = 3 * k * Nat.totient P := by
    unfold Phi
    have hfilt : (Finset.Icc 1 (3 * k * P - 1)).filter (fun x => Rough (nextPrime p) x) =
        (Finset.Icc 1 (3 * k * P)).filter (fun x => x.Coprime P) := by
      ext x; simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hxu⟩, hr⟩
        exact ⟨⟨hx1, by omega⟩, (coprime_primorial_iff_rough_next hp hx1).mpr hr⟩
      · rintro ⟨⟨hx1, hxu⟩, hc⟩
        have hne : x ≠ 3 * k * P := by
          intro heq; subst heq
          have hP_dvd : P ∣ 3 * k * P := dvd_mul_left P (3 * k)
          have : P ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hP_dvd dvd_rfl
          have := Nat.le_of_dvd one_pos this
          omega
        exact ⟨⟨hx1, by omega⟩, (coprime_primorial_iff_rough_next hp hx1).mp hc⟩
    rw [hfilt, card_coprime_mul (3 * k) P hP_pos]
  calc Phi p m
      ≤ Phi p ((k + 1) * P) := phi_mono hm_lt
    _ = (k + 1) * p * Nat.totient P₀ := hPhi_p
    _ ≤ 3 * k * (p - 1) * Nat.totient P₀ := by
        refine Nat.mul_le_mul_right _ ?_
        have h1 : (k + 1) * p ≤ 3 * k * (p - 1) := by
          zify [hp.pos]
          nlinarith
        exact h1
    _ = 3 * k * Nat.totient P := by rw [htot]; ring
    _ = Phi (nextPrime p) (3 * k * P - 1) := hPhi_q.symm
    _ ≤ Phi (nextPrime p) (3 * m - 1) := phi_mono h3m_ge

private lemma phi_le_coprime30 {p N : ℕ} (hp7 : 7 ≤ p) :
    Phi p N ≤ 8 * (N / 30 + 1) := by
  have hsub : (Finset.Icc 1 N).filter (fun x => Rough p x) ⊆
      (Finset.Icc 1 ((N / 30 + 1) * 30)).filter (fun x => x.Coprime 30) := by
    intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    refine ⟨⟨hx.1.1, by omega⟩, ?_⟩
    by_contra hnc
    set s := (Nat.gcd x 30).minFac
    have hs : s.Prime := Nat.minFac_prime hnc
    have hsg : s ∣ Nat.gcd x 30 := Nat.minFac_dvd _
    have hsx : s ∣ x := dvd_trans hsg (Nat.gcd_dvd_left _ _)
    have hs30 : s ∣ 30 := dvd_trans hsg (Nat.gcd_dvd_right _ _)
    have hge : p ≤ s := (rough_iff_forall_prime hx.1.1).mp hx.2 s hs hsx
    have hs5 : s ≤ 5 := by
      have hle30 : s ≤ 30 := Nat.le_of_dvd (by decide) hs30
      interval_cases s <;> first | omega | exact absurd hs (by decide)
    omega
  calc Phi p N
      ≤ ((Finset.Icc 1 ((N / 30 + 1) * 30)).filter (fun x => x.Coprime 30)).card :=
        Finset.card_le_card hsub
    _ = (N / 30 + 1) * Nat.totient 30 := card_coprime_mul (N / 30 + 1) 30 (by decide)
    _ = 8 * (N / 30 + 1) := by
        have ht : Nat.totient 30 = 8 := by decide
        rw [ht, mul_comm]

/-! ### Section 4: Chebyshev / Bertrand prime-counting bound -/

private lemma centralBinom_le_with_primes (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
  have hm_pos : 0 < m := by omega
  have h2m_pos : 1 ≤ 2 * m := by omega
  let f : ℕ → ℕ := fun x => x ^ m.centralBinom.factorization x
  have hfull : m.centralBinom = ∏ x ∈ (Finset.range (2 * m + 1)).filter Nat.Prime, f x := by
    rw [← m.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom h, pow_zero]
  let S_all := (Finset.range (2 * m + 1)).filter Nat.Prime
  let S_lo := (Finset.range (2 * m / 3 + 1)).filter Nat.Prime
  let S_hi := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [S_lo, S_hi, mem_filter, mem_range, mem_Ioc] at hx1 hx2
    omega
  have hprod_eq : ∏ x ∈ S_all, f x = (∏ x ∈ S_lo, f x) * (∏ x ∈ S_hi, f x) := by
    rw [← Finset.prod_union hdisj]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro x hx
      simp only [S_all, S_lo, S_hi, mem_union, mem_filter, mem_range, mem_Ioc] at hx ⊢
      rcases hx with ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩ <;> exact ⟨by omega, h2⟩
    · intro x hx hnot
      simp only [S_all, S_lo, S_hi, mem_union, mem_filter, mem_range, mem_Ioc] at hx hnot
      have h1 : ¬ x < 2 * m / 3 + 1 := fun h => hnot (Or.inl ⟨h, hx.2⟩)
      have h2 : ¬ (m < x ∧ x ≤ 2 * m) := fun h => hnot (Or.inr ⟨h, hx.2⟩)
      have hmid : 2 * m / 3 < x ∧ x ≤ m := by omega
      have h2x : 2 * m < 3 * x := by omega
      dsimp only [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hmid.2 h2x, pow_zero]
  rw [hfull, hprod_eq]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Finset.prod_filter_mul_prod_filter_not S_lo (· ≤ Nat.sqrt (2 * m))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le (by omega) : f p ≤ 2 * m)).trans ?_
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * m))).card = Nat.sqrt (2 * m) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right h2m_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      simp only [S_lo, mem_filter, mem_Icc] at hx ⊢
      exact ⟨hx.1.2.one_lt.le, hx.2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' (g := fun p => p) fun p hp => ?_).trans ?_
      · simp only [S_lo, mem_filter] at hp
        have hle1 : m.centralBinom.factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp.2))
        exact (Nat.pow_le_pow_right hp.1.2.one_lt.le hle1).trans (pow_one p).le
      · refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
        intro p hp _
        simp only [mem_filter] at hp
        exact hp.2.one_lt.le
  · refine (Finset.prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le (by omega) : f p ≤ 2 * m)).trans ?_
    rw [Finset.prod_const]

private lemma chebyshev_prime_count_nat {m : ℕ} (hm : 4 ≤ m) :
    2 * (m - 2 * m / 3) < (Nat.log 2 (2 * m) + 1) *
      (1 + Nat.sqrt (2 * m) + ((Finset.Ioc m (2 * m)).filter Nat.Prime).card) := by
  set k := ((Finset.Ioc m (2 * m)).filter Nat.Prime).card
  set s := Nat.log 2 (2 * m) + 1
  have hcb : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm
  have hub := centralBinom_le_with_primes m (by omega)
  have h1 : 4 ^ m < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ k) :=
    lt_of_lt_of_le hcb (Nat.mul_le_mul_left m hub)
  have h2 : 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) <
      (2 * m) ^ (1 + Nat.sqrt (2 * m) + k) * 4 ^ (2 * m / 3) := by
    have hpow : 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) = 4 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    calc 4 ^ m < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ k) := h1
      _ ≤ (2 * m) * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ k) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (2 * m) ^ (1 + Nat.sqrt (2 * m) + k) * 4 ^ (2 * m / 3) := by
        rw [pow_add, pow_add, pow_one]; ring
  have h3 : 4 ^ (m - 2 * m / 3) < (2 * m) ^ (1 + Nat.sqrt (2 * m) + k) :=
    Nat.lt_of_mul_lt_mul_right h2
  have h2ms : 2 * m < 2 ^ s := Nat.lt_pow_succ_log_self (by decide) (2 * m)
  have h4 : 2 ^ (2 * (m - 2 * m / 3)) < 2 ^ (s * (1 + Nat.sqrt (2 * m) + k)) := by
    calc 2 ^ (2 * (m - 2 * m / 3))
        = (2 ^ 2) ^ (m - 2 * m / 3) := by rw [pow_mul]
      _ = 4 ^ (m - 2 * m / 3) := by norm_num
      _ < (2 * m) ^ (1 + Nat.sqrt (2 * m) + k) := h3
      _ ≤ (2 ^ s) ^ (1 + Nat.sqrt (2 * m) + k) := Nat.pow_le_pow_left h2ms.le _
      _ = 2 ^ (s * (1 + Nat.sqrt (2 * m) + k)) := by rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4

/-! ### Section 5: Pure-Nat arithmetic for `m ≥ 4327` and witness primes for `m ≤ 4326` -/

private lemma pow_two_gt_quad {k : ℕ} (hk : 25 ≤ k) :
    3200 * (3 * k + 2) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hquad : 3200 * (3 * (n + 1) + 2) ^ 2 ≤ 2 * (3200 * (3 * n + 2) ^ 2) := by nlinarith
    calc 3200 * (3 * (n + 1) + 2) ^ 2
        ≤ 2 * (3200 * (3 * n + 2) ^ 2) := hquad
      _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (n + 1) := by ring

private lemma large_m_arith {p m : ℕ} (hp11 : 11 ≤ p) (hpm2 : p ^ 2 ≤ m)
    (hm4327 : 4327 ≤ m) (hm_lt : m < 4 ^ p) :
    (Nat.log 2 (2 * m) + 1) * (Nat.sqrt (2 * m) + 8 * ((m / p) / 30 + 1)) ≤
      2 * (m - 2 * m / 3) := by
  set s := Nat.log 2 (2 * m) + 1
  set r := Nat.sqrt (2 * m)
  set B := 8 * ((m / p) / 30 + 1)
  have hB : 15 * p * B ≤ 4 * m + 120 * p := by
    have h1 : 30 * ((m / p) / 30) ≤ m / p := Nat.mul_div_le (m / p) 30
    have h2 : p * (30 * ((m / p) / 30)) ≤ p * (m / p) := Nat.mul_le_mul_left p h1
    have h3 : p * (m / p) ≤ m := Nat.mul_div_le m p
    have h4 : 30 * p * ((m / p) / 30) ≤ m := by nlinarith
    dsimp only [B]
    nlinarith
  have hr2 : r * r ≤ 2 * m := Nat.sqrt_le (2 * m)
  have hrhs : 2 * m ≤ 3 * (2 * (m - 2 * m / 3)) := by omega
  suffices hmain : s * (15 * p * r + 4 * m + 120 * p) ≤ 10 * p * m by
    have hstep : 45 * p * (s * (r + B)) ≤ 45 * p * (2 * (m - 2 * m / 3)) := by
      have hmul : 15 * p * (r + B) ≤ 15 * p * r + 4 * m + 120 * p := by nlinarith
      calc 45 * p * (s * (r + B))
          = 3 * s * (15 * p * (r + B)) := by ring
        _ ≤ 3 * s * (15 * p * r + 4 * m + 120 * p) := Nat.mul_le_mul_left _ hmul
        _ = 3 * (s * (15 * p * r + 4 * m + 120 * p)) := by ring
        _ ≤ 3 * (10 * p * m) := Nat.mul_le_mul_left 3 hmain
        _ = 15 * p * (2 * m) := by ring
        _ ≤ 15 * p * (3 * (2 * (m - 2 * m / 3))) := Nat.mul_le_mul_left _ hrhs
        _ = 45 * p * (2 * (m - 2 * m / 3)) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by omega)
  have hs_le : s ≤ 2 * p + 1 := by
    have h2m : 2 * m < 2 ^ (2 * p + 1) := by
      calc 2 * m < 2 * 4 ^ p := by omega
        _ = 2 * (2 ^ 2) ^ p := by norm_num
        _ = 2 ^ (2 * p + 1) := by rw [← pow_mul, pow_succ]; ring
    have hlog := Nat.log_lt_of_lt_pow (by omega : 2 * m ≠ 0) h2m
    omega
  by_cases hm_big : 1600 * p ^ 2 ≤ m
  · -- Branch 1: m ≥ 1600 * p^2
    have h28 : 28 * p * r ≤ m := by
      by_contra h; push Not at h
      nlinarith only [h, hr2, hm_big]
    have h28m : 28 * (s * (15 * p * r + 4 * m + 120 * p)) ≤ 28 * (10 * p * m) := by
      have h1 : 28 * (15 * p * r + 4 * m + 120 * p) ≤ 127 * m + 3360 * p := by nlinarith only [h28]
      have h2 : s * (127 * m + 3360 * p) ≤ (2 * p + 1) * (127 * m + 3360 * p) :=
        Nat.mul_le_mul_right _ hs_le
      nlinarith only [h1, h2, hp11, hm_big]
    exact Nat.le_of_mul_le_mul_left h28m (by decide)
  · push Not at hm_big
    by_cases hp75 : 75 ≤ p
    · -- Branch 2: p ≥ 75 and p^2 ≤ m < 1600 * p^2
      have h2m_lt : 2 * m < 2 ^ (p / 3) := by
        have hk25 : 25 ≤ p / 3 := by omega
        have hp_le : p ≤ 3 * (p / 3) + 2 := by omega
        calc 2 * m < 3200 * p ^ 2 := by omega
          _ ≤ 3200 * (3 * (p / 3) + 2) ^ 2 := Nat.mul_le_mul_left 3200 (Nat.pow_le_pow_left hp_le 2)
          _ < 2 ^ (p / 3) := pow_two_gt_quad hk25
      have hs3 : 3 * s ≤ p := by
        have hlog := Nat.log_lt_of_lt_pow (by omega : 2 * m ≠ 0) h2m_lt
        omega
      have h2pr : 2 * p * r ≤ 3 * m := by
        by_contra h; push Not at h
        nlinarith only [h, hr2, hpm2]
      have h6m : 6 * (s * (15 * p * r + 4 * m + 120 * p)) ≤ 6 * (10 * p * m) := by
        have h1 : 2 * (15 * p * r + 4 * m + 120 * p) ≤ 53 * m + 240 * p := by nlinarith only [h2pr]
        have h2 : 3 * s * (53 * m + 240 * p) ≤ p * (53 * m + 240 * p) :=
          Nat.mul_le_mul_right _ hs3
        nlinarith only [h1, h2, hp75, hpm2]
      exact Nat.le_of_mul_le_mul_left h6m (by decide)
    · -- Branch 3: 11 ≤ p ≤ 74 and 4327 ≤ m < 1600 * p^2 < 8761600
      have hbucket : ∀ (lo smax c : ℕ), lo ≤ m → 2 * m < 2 ^ smax →
          c ^ 2 ≤ 2 * lo → 1 ≤ c →
          smax * (30 * p * m + 4 * c * m + 120 * c * p) ≤ 10 * c * p * m →
          s * (15 * p * r + 4 * m + 120 * p) ≤ 10 * p * m := by
        intro lo smax c hlo h2m_lt hc2 hc1 htarget
        have hs_b : s ≤ smax := by
          have := Nat.log_lt_of_lt_pow (by omega : 2 * m ≠ 0) h2m_lt; omega
        have hcr : c * r ≤ 2 * m := by
          have hcr_le : c ≤ r := Nat.le_sqrt.mpr (by nlinarith only [hc2, hlo])
          calc c * r ≤ r * r := Nat.mul_le_mul_right r hcr_le
            _ ≤ 2 * m := hr2
        have hcm : c * (s * (15 * p * r + 4 * m + 120 * p)) ≤ c * (10 * p * m) := by
          have h1 : c * (15 * p * r + 4 * m + 120 * p) ≤ 30 * p * m + 4 * c * m + 120 * c * p := by
            nlinarith only [hcr]
          have h2 : s * (30 * p * m + 4 * c * m + 120 * c * p) ≤
              smax * (30 * p * m + 4 * c * m + 120 * c * p) := Nat.mul_le_mul_right _ hs_b
          nlinarith only [h1, h2, htarget]
        exact Nat.le_of_mul_le_mul_left hcm hc1
      by_cases hb1 : m ≤ 8191
      · exact hbucket 4327 14 93 hm4327 (by rw [show 2 ^ 14 = 16384 by norm_num]; omega)
          (by norm_num) (by decide) (by nlinarith only [hp11, hm4327])
      · by_cases hb2 : m ≤ 16383
        · have hlo : 8192 ≤ m := by omega
          exact hbucket 8192 15 128 hlo (by rw [show 2 ^ 15 = 32768 by norm_num]; omega)
            (by norm_num) (by decide) (by nlinarith only [hp11, hlo])
        · by_cases hb3 : m ≤ 65535
          · have hlo : 16384 ≤ m := by omega
            exact hbucket 16384 17 181 hlo (by rw [show 2 ^ 17 = 131072 by norm_num]; omega)
              (by norm_num) (by decide) (by nlinarith only [hp11, hlo])
          · by_cases hb4 : m ≤ 262143
            · have hlo : 65536 ≤ m := by omega
              exact hbucket 65536 19 362 hlo (by rw [show 2 ^ 19 = 524288 by norm_num]; omega)
                (by norm_num) (by decide) (by nlinarith only [hp11, hlo])
            · by_cases hb5 : m ≤ 1048575
              · have hlo : 262144 ≤ m := by omega
                have hp13 : 13 ≤ p := by
                  by_contra h
                  have h1 : p ≤ 12 := by omega
                  have h2 : p ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left h1 2
                  omega
                exact hbucket 262144 21 724 hlo (by rw [show 2 ^ 21 = 2097152 by norm_num]; omega)
                  (by norm_num) (by decide) (by nlinarith only [hp13, hlo])
              · have hlo : 1048576 ≤ m := by omega
                have hp26 : 26 ≤ p := by
                  by_contra h
                  have h1 : p ≤ 25 := by omega
                  have h2 : p ^ 2 ≤ 25 ^ 2 := Nat.pow_le_pow_left h1 2
                  omega
                have hm_ub : m < 8761600 := by
                  have h1 : p ≤ 74 := by omega
                  have h2 : p ^ 2 ≤ 74 ^ 2 := Nat.pow_le_pow_left h1 2
                  omega
                exact hbucket 1048576 25 1448 hlo (by rw [show 2 ^ 25 = 33554432 by norm_num]; omega)
                  (by norm_num) (by decide) (by nlinarith only [hp26, hlo])

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlyInc (b :: t)

private lemma isStrictlyInc_lt : ∀ (a : ℕ) (L : List ℕ),
    isStrictlyInc (a :: L) = true → ∀ x ∈ L, a < x
  | _, [], _, _, hx => nomatch hx
  | a, b :: t, h, x, hx => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (isStrictlyInc_lt b t h.2 x hxt)

private lemma isStrictlyInc_nodup : ∀ (L : List ℕ), isStrictlyInc L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: t, h => by
    have hlt := isStrictlyInc_lt a (b :: t) h
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => (hlt a ha).false, isStrictlyInc_nodup (b :: t) h.2⟩

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hlt : d < 79) :
    d ∈ smallPrimes := by
  by_cases h2 : d = 2
  · subst h2; decide
  by_cases h3 : d = 3
  · subst h3; decide
  by_cases h5 : d = 5
  · subst h5; decide
  by_cases h7 : d = 7
  · subst h7; decide
  have hnd : ∀ q : ℕ, q.Prime → d ≠ q → d % q ≠ 0 := by
    intro q hq hne h0
    have hdvd : q ∣ d := Nat.dvd_of_mod_eq_zero h0
    rcases hd.eq_one_or_self_of_dvd q hdvd with hq1 | hqd
    · exact hq.ne_one hq1
    · exact hne hqd.symm
  have hm2 : d % 2 ≠ 0 := hnd 2 (by decide) h2
  have hm3 : d % 3 ≠ 0 := hnd 3 (by decide) h3
  have hm5 : d % 5 ≠ 0 := hnd 5 (by decide) h5
  have hm7 : d % 7 ≠ 0 := hnd 7 (by decide) h7
  have hall : (List.range 79).all (fun n =>
      decide (n < 2 ∨ n % 2 = 0 ∨ n % 3 = 0 ∨ n % 5 = 0 ∨ n % 7 = 0 ∨ n ∈ smallPrimes)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have hmem := hall d (List.mem_range.mpr hlt)
  rw [decide_eq_true_eq] at hmem
  have hd2 : 2 ≤ d := hd.two_le
  rcases hmem with h | h | h | h | h | h
  · omega
  · exact absurd h hm2
  · exact absurd h hm3
  · exact absurd h hm5
  · exact absurd h hm7
  · exact h

private def checkWitnessList (R U : ℕ) (L : List ℕ) : Bool :=
  isStrictlyInc L &&
    L.all (fun q => decide (R < q ∧ q ≤ U ∧ 2 ≤ q ∧ q < 6241) &&
      smallPrimes.all (fun d => decide (q ≤ d ∨ q % d ≠ 0)))

private lemma primes_card_ge_of_witness {R U : ℕ} (L : List ℕ)
    (hok : checkWitnessList R U L = true) :
    L.length ≤ ((Finset.Ioc R U).filter Nat.Prime).card := by
  unfold checkWitnessList at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hinc, hall⟩ := hok
  have hnodup : L.Nodup := isStrictlyInc_nodup L hinc
  have hsub : L.toFinset ⊆ (Finset.Ioc R U).filter Nat.Prime := by
    intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨⟨hRq, hqU, hq2, hq_ub⟩, hndvd⟩ := hall q hq
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨hRq, hqU⟩, ?_⟩
    by_contra hnp
    set d := q.minFac
    have hdp : d.Prime := Nat.minFac_prime (by omega)
    have hdq : d ∣ q := Nat.minFac_dvd q
    have hd_sq : d ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
    have hd_lt79 : d < 79 := by nlinarith
    have hd_ltq : d < q := by
      have : d ≤ q := Nat.le_of_dvd (by omega) hdq
      have hne : d ≠ q := fun heq => hnp (heq ▸ hdp)
      omega
    have hd_mem : d ∈ smallPrimes := prime_mem_smallPrimes hdp hd_lt79
    rcases hndvd d hd_mem with hle | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdq)
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ ((Finset.Ioc R U).filter Nat.Prime).card := Finset.card_le_card hsub

private lemma small_interval_primes {p m : ℕ} (hp7 : 7 ≤ p) (hm49 : 49 ≤ m)
    (hm4326 : m ≤ 4326) (hm_ltP : m < primorial p) :
    8 * ((m / p) / 30 + 1) ≤ ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card := by
  have hstep : ∀ (L R need : ℕ) (W : List ℕ),
      L ≤ m → m ≤ R → 8 * ((m / p) / 30 + 1) ≤ need →
      W.length = need → checkWitnessList R (3 * L - 1) W = true →
      8 * ((m / p) / 30 + 1) ≤ ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card := by
    intro L R need W hL hR hneed hlen hok
    have hsub : (Finset.Ioc R (3 * L - 1)).filter Nat.Prime ⊆
        (Finset.Ioc m (3 * m - 1)).filter Nat.Prime := by
      intro x hx
      simp only [mem_filter, mem_Ioc] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    calc 8 * ((m / p) / 30 + 1) ≤ need := hneed
      _ = W.length := hlen.symm
      _ ≤ ((Finset.Ioc R (3 * L - 1)).filter Nat.Prime).card := primes_card_ge_of_witness W hok
      _ ≤ ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card := Finset.card_le_card hsub
  have hp11_of : 210 ≤ m → 11 ≤ p := by
    intro h210
    have hP7 : primorial 7 = 210 := by decide
    by_contra hlt; push Not at hlt
    have hle7 : p ≤ 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    have hpm : primorial p ≤ primorial 10 := primorial_mono (by omega)
    have hP10 : primorial 10 = 210 := by decide
    omega
  by_cases h1 : m ≤ 100
  · refine hstep 49 100 8 [101, 103, 107, 109, 113, 127, 131, 137] hm49 h1 ?_ rfl (by decide)
    have : m / p < 15 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [h1, hp7])
    omega
  · by_cases h2 : m ≤ 209
    · refine hstep 101 209 8 [211, 223, 227, 229, 233, 239, 241, 251] (by omega) h2 ?_ rfl (by decide)
      have : m / p < 30 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [h2, hp7])
      omega
    · have hp11 : 11 ≤ p := hp11_of (by omega)
      by_cases h3 : m ≤ 419
      · refine hstep 210 419 16
          [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
          (by omega) h3 ?_ rfl (by decide)
        have : m / p < 39 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [h3, hp11])
        omega
      · by_cases h4 : m ≤ 839
        · refine hstep 420 839 24
            [853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
             937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013]
            (by omega) h4 ?_ rfl (by decide)
          have : m / p < 77 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [h4, hp11])
          omega
        · by_cases h5 : m ≤ 1679
          · refine hstep 840 1679 48
              [1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
               1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
               1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979,
               1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063]
              (by omega) h5 ?_ rfl (by decide)
            have : m / p < 153 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [h5, hp11])
            omega
          · by_cases h6 : m ≤ 3359
            · refine hstep 1680 3359 88
                [3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463,
                 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547,
                 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637,
                 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733,
                 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847,
                 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
                 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027,
                 4049, 4051, 4057, 4073]
                (by omega) h6 ?_ rfl (by decide)
              have : m / p < 306 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [h6, hp11])
              omega
            · refine hstep 3360 4326 112
                [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
                 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519,
                 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639,
                 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729,
                 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831,
                 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951,
                 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023,
                 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147,
                 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261,
                 5273, 5279, 5281, 5297]
                (by omega) hm4326 ?_ rfl (by decide)
              have : m / p < 394 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith only [hm4326, hp11])
              omega

/-! ### Section 6: Core inequality `Phi p m ≤ Phi (nextPrime p) (3 * m - 1)` and Main Theorem -/

private lemma phi_le_one_of_lt {p N : ℕ} (hN : N < p) : Phi p N ≤ 1 := by
  unfold Phi
  have hsub : (Finset.Icc 1 N).filter (fun x => Rough p x) ⊆ {1} := by
    intro x hx
    simp only [mem_filter, mem_Icc, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | hge
    · rfl
    · have : x.minFac ≤ x := Nat.minFac_le (by omega)
      omega
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma phi_three_mul_sub_one_ge {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Phi p m ≤ Phi (nextPrime p) (3 * m - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [nextPrime_two]
    have hPhi2 : Phi 2 m ≤ m := by
      unfold Phi
      calc ((Finset.Icc 1 m).filter (fun x => Rough 2 x)).card
          ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
        _ = m := by rw [Nat.card_Icc]; omega
    have hPhi3 : m ≤ Phi 3 (3 * m - 1) := by
      unfold Phi
      have hcard : m = (Finset.range m).card := (Finset.card_range m).symm
      rw [hcard]
      refine Finset.card_le_card_of_injOn (fun i => 2 * i + 1) ?_ ?_
      · intro i hi
        simp only [mem_coe, mem_range, mem_filter, mem_Icc] at hi ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        by_cases hi0 : i = 0
        · left; omega
        · right
          have hmf_p : (2 * i + 1).minFac.Prime := Nat.minFac_prime (by omega)
          have hmf_ne2 : (2 * i + 1).minFac ≠ 2 := by
            intro h2
            have : 2 ∣ 2 * i + 1 := by
              have hd := Nat.minFac_dvd (2 * i + 1)
              rwa [h2] at hd
            omega
          have := hmf_p.two_le
          omega
      · intro i₁ _ i₂ _ h; dsimp only at h; omega
    exact hPhi2.trans hPhi3
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hmltp : m < p
    · exact (phi_le_one_of_lt hmltp).trans (phi_pos (by omega))
    · push Not at hmltp
      by_cases hmltp2 : m < p ^ 2
      · rw [phi_split hp]
        have hmp : m / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hmltp2)
        have h1 : Phi p (m / p) ≤ 1 := phi_le_one_of_lt hmp
        obtain ⟨r, hrp, hmr, hr2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
        have hpr1 : 1 ≤ ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card :=
          Finset.card_pos.mpr ⟨r, by simp only [mem_filter, mem_Ioc]; exact ⟨⟨hmr, by omega⟩, hrp⟩⟩
        calc Phi (nextPrime p) m + Phi p (m / p)
            ≤ Phi (nextPrime p) m + ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card :=
              Nat.add_le_add_left (h1.trans hpr1) _
          _ ≤ Phi (nextPrime p) (3 * m - 1) := phi_sub_ge_primes_Ioc hmltp (by omega)
      · push Not at hmltp2
        by_cases hmP : primorial p ≤ m
        · exact phi_ge_of_ge_primorial hp hp3 hmP
        · push Not at hmP
          have hpne3 : p ≠ 3 := by
            intro h3; subst h3
            have hP3 : primorial 3 = 6 := by decide
            omega
          have hp5 : 5 ≤ p := by
            rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩
            omega
          rw [phi_split hp]
          suffices hpr : Phi p (m / p) ≤ ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card by
            exact (Nat.add_le_add_left hpr _).trans (phi_sub_ge_primes_Ioc hmltp (by omega))
          by_cases hp5_eq : p = 5
          · subst hp5_eq
            have hP5 : primorial 5 = 30 := by decide
            have hle2 : Phi 5 (m / 5) ≤ 2 := by
              have hdiv5 : m / 5 ≤ 5 := by omega
              have h5 : Phi 5 5 ≤ 2 := by
                unfold Phi
                have hsub : (Finset.Icc 1 5).filter (fun x => Rough 5 x) ⊆ {1, 5} := by
                  intro x hx
                  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton] at hx ⊢
                  rcases hx.2 with rfl | hge
                  · left; rfl
                  · have hmf : x.minFac ≤ x := Nat.minFac_le (by omega)
                    right; omega
                exact (Finset.card_le_card hsub).trans (by decide)
              exact (phi_mono hdiv5).trans h5
            have hge2 : 2 ≤ ((Finset.Ioc m (3 * m - 1)).filter Nat.Prime).card := by
              have hsub : ({31, 37} : Finset ℕ) ⊆ (Finset.Ioc m (3 * m - 1)).filter Nat.Prime := by
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp only [mem_filter, mem_Ioc]
                · exact ⟨⟨by omega, by omega⟩, by decide⟩
                · exact ⟨⟨by omega, by omega⟩, by decide⟩
              exact le_trans (by decide : 2 ≤ ({31, 37} : Finset ℕ).card) (Finset.card_le_card hsub)
            exact hle2.trans hge2
          · have hp7 : 7 ≤ p := by
              rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩
              omega
            have hPhi30 : Phi p (m / p) ≤ 8 * ((m / p) / 30 + 1) := phi_le_coprime30 hp7
            by_cases hm4326 : m ≤ 4326
            · have hm49 : 49 ≤ m := by nlinarith
              exact hPhi30.trans (small_interval_primes hp7 hm49 hm4326 hmP)
            · push Not at hm4326
              have hp11 : 11 ≤ p := by
                by_contra hlt; push Not at hlt
                have hle : primorial p ≤ primorial 10 := primorial_mono (by omega)
                have hP10 : primorial 10 = 210 := by decide
                omega
              have hm_4p : m < 4 ^ p := lt_of_lt_of_le hmP (primorial_le_four_pow p)
              have harith := large_m_arith hp11 hmltp2 (by omega) hm_4p
              have hcheb := chebyshev_prime_count_nat (by omega : 4 ≤ m)
              have hk_ge : 8 * ((m / p) / 30 + 1) ≤ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
                by_contra hlt; push Not at hlt
                have h1 : 1 + Nat.sqrt (2 * m) + ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤
                    Nat.sqrt (2 * m) + 8 * ((m / p) / 30 + 1) := by omega
                have h2 := Nat.mul_le_mul_left (Nat.log 2 (2 * m) + 1) h1
                omega
              have hsub : (Finset.Ioc m (2 * m)).filter Nat.Prime ⊆
                  (Finset.Ioc m (3 * m - 1)).filter Nat.Prime := by
                intro x hx
                simp only [mem_filter, mem_Ioc] at hx ⊢
                exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
              exact hPhi30.trans (hk_ge.trans (Finset.card_le_card hsub))

private lemma B_lt_three_mul_S {n : ℕ} (hn : 2 ≤ n) : B n < 3 * S n := by
  set p := n.minFac
  set q := nextPrime p
  set m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := nextPrime_prime p
  have hmul : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 1 ≤ m := by
    by_contra h0; push Not at h0; interval_cases m; simp at hmul; omega
  have hSn : q * m ≤ S n := by
    rw [← hmul, S_mul hp.ne_zero (by omega), S_prime hp]
    exact Nat.mul_le_mul_left q (le_S hm)
  have hphi : Phi p m ≤ Phi q (3 * m - 1) := phi_three_mul_sub_one_ge hp hm
  have hidx : idx n = Phi p m := idx_eq_phi hn
  have hidx_pos : 1 ≤ idx n := hidx ▸ phi_pos hm
  have hcnt : Nat.count (fun k => 2 ≤ k ∧ k.minFac = q) (q * (3 * m - 1) + 1) =
      Phi q (3 * m - 1) := by
    rw [Nat.count_eq_card_filter_range, ← card_minFac_eq_phi hq]
    congr 1; ext k
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hk, hk2, hmf⟩; exact ⟨⟨hk2, by omega⟩, hmf⟩
    · rintro ⟨⟨hk2, hku⟩, hmf⟩; exact ⟨by omega, hk2, hmf⟩
  have hlt_cnt : idx n - 1 < Nat.count (fun k => 2 ≤ k ∧ k.minFac = q) (q * (3 * m - 1) + 1) := by
    rw [hcnt]; omega
  have hB_lt : B n < q * (3 * m - 1) + 1 := by
    unfold B
    rw [if_neg (by omega)]
    exact Nat.nth_lt_of_lt_count hlt_cnt
  have hq1 : 1 ≤ q := hq.pos
  have hlt_3qm : q * (3 * m - 1) + 1 ≤ 3 * (q * m) := by
    have : q * (3 * m - 1) + q = 3 * (q * m) := by
      zify [show 1 ≤ 3 * m by omega]; ring
    have : 2 ≤ q := hq.two_le
    omega
  nlinarith

theorem main_proof :
    {n : ℕ | 1 ≤ n ∧ S n = B n} = {n : ℕ | 1 ≤ n ∧ S n / Nat.gcd (S n) (B n) = 1} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, heq⟩
    refine ⟨hn, ?_⟩
    rw [heq, Nat.gcd_self, Nat.div_self (heq ▸ S_pos n)]
  · rintro ⟨hn, hdiv⟩
    refine ⟨hn, ?_⟩
    by_cases hn1 : n = 1
    · subst hn1; simp [S_one, B]
    · have hn2 : 2 ≤ n := by omega
      have hS_pos : 0 < S n := S_pos n
      have hg_pos : 0 < Nat.gcd (S n) (B n) := Nat.gcd_pos_of_pos_left (B n) hS_pos
      have hS_eq_g : S n = Nat.gcd (S n) (B n) := by
        have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (S n) (B n))
        rw [hdiv, one_mul] at hmul
        exact hmul.symm
      have hdvd : S n ∣ B n := hS_eq_g ▸ Nat.gcd_dvd_right (S n) (B n)
      obtain ⟨c, hc⟩ := hdvd
      have hB_pos : 0 < B n := lt_of_lt_of_le (by decide) (B_mem hn2).1
      have hc_pos : 1 ≤ c := by
        by_contra h0; push Not at h0; interval_cases c; simp at hc; omega
      have hc_lt3 : c < 3 := by
        have hlt := B_lt_three_mul_S hn2
        rw [hc] at hlt
        nlinarith
      have hc_odd : Odd c := by
        have hBo := B_odd hn2
        rw [hc] at hBo
        exact (Nat.odd_mul.mp hBo).2
      have hc1 : c = 1 := by
        rcases hc_odd with ⟨t, ht⟩
        omega
      rw [hc, hc1, mul_one]

end OEISA280693Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280693.main :=
  OEISA280693Proof.main_proof
