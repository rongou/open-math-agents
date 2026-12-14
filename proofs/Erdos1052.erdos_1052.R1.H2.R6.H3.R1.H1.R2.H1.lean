import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H1.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.AuxStep
open Polynomial

noncomputable def F (n : ℕ) := (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs

lemma divF {d n : ℕ} (hd : d ∣ n) (hlt : d < n) :
    (2 ^ d - 1) * F n ∣ 2 ^ n - 1 := by
  have h := map_dvd (evalRingHom (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  change eval (2:ℤ) ((X^d - 1) * cyclotomic n ℤ) ∣ eval (2:ℤ) (X^n - 1) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  have e (k : ℕ) : ((2 : ℤ)^k - 1).natAbs = 2^k - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge (show 1 ≤ (2:ℕ)^k by exact Nat.one_le_pow _ _ (by decide))
  simpa only [Int.natAbs_mul, e, F] using Int.natAbs_dvd_natAbs.mpr h

lemma lower {p d : ℕ} (hp : 3 ≤ p) (hd : 2 ≤ d) (hn : 6 < d*p)
    (hpr : p.Prime) : p < F (d*p) := by
  have hpow : p ≤ (2^p - 1 : ℝ) := by
    have h : p + 1 ≤ 2^p := Nat.lt_two_pow_self
    have h' : (p : ℝ) + 1 ≤ 2^p := by exact_mod_cast h
    linarith
  have hbig : 1 < (2:ℝ)^p := by linarith [(show (3:ℝ) ≤ p by exact_mod_cast hp)]
  have lo := sub_one_pow_totient_lt_cyclotomic_eval hd hbig
  have ht := Nat.totient_pos.mpr (show 0 < d by omega)
  suffices hh : (p:ℝ) < eval 2 (cyclotomic (d*p) ℝ) by
    have e := cyclotomic.eval_apply (2:ℤ) (d*p) (Int.castRingHom ℝ)
    simp at e
    rw [e] at hh
    have hh' : (p:ℤ) < eval 2 (cyclotomic (d*p) ℤ) := by exact_mod_cast hh
    unfold F
    omega
  rw [← expand_eval] at lo
  by_cases h : p ∣ d
  · rw [cyclotomic_expand_eq_cyclotomic hpr h] at lo
    exact lt_of_le_of_lt (hpow.trans (le_self_pow₀ (by linarith [(show (3:ℝ) ≤ p by exact_mod_cast hp)]) ht.ne')) lo
  rw [cyclotomic_expand_eq_cyclotomic_mul hpr h, eval_mul] at lo
  have up := cyclotomic_eval_le_add_one_pow_totient (show (1:ℝ) < 2 by norm_num) d
  have pos := sub_one_pow_totient_lt_cyclotomic_eval hd (show (1:ℝ) < 2 by norm_num)
  norm_num at pos up
  have bound : (p:ℝ) * 3^d.totient ≤ (2^p - 1 : ℝ)^d.totient := by
    rw [← le_div_iff₀ (by positivity), ← div_pow]
    by_cases h3 : p = 3
    · subst p
      have ht2 : 2 ≤ d.totient := by
        by_contra! hle
        have := Nat.totient_eq_one_iff.mp (show d.totient = 1 by omega)
        omega
      exact le_trans (by norm_num : (3:ℝ) ≤ ((2^3-1)/3:ℝ)^2)
        (pow_le_pow_right₀ (by norm_num) ht2)
    · have h4 : 4 ≤ p := by omega
      have he : 3*p+1 ≤ 2^p := by
        clear * - h4
        induction p, h4 using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [pow_succ]; omega
      have he' : 3*(p:ℝ)+1 ≤ 2^p := by exact_mod_cast he
      have hp' : (4:ℝ) ≤ p := by exact_mod_cast h4
      exact le_trans (by linarith : (p:ℝ) ≤ (2^p-1)/3) (le_self_pow₀ (by linarith) ht.ne')
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left up (Nat.cast_nonneg p)).trans_lt
    (bound.trans_lt lo)) (by linarith)

lemma small {n p : ℕ} (hn : 6 < n) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : p ≤ n) (hf : p ∣ F n) :
    p ∣ n ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) ∧ padicValNat p (F n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
  have : NeZero (m : ZMod p) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff m p).mp h)⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hr : IsPrimitiveRoot (2 : ZMod p) m := by
    apply (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := k) (p := p)).mp
    rw [← he, IsRoot.def]
    have h : (p : ℤ) ∣ eval 2 (cyclotomic n ℤ) :=
      Int.natAbs_dvd_natAbs.mp (by simpa [F] using hf)
    simpa using (cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod p))).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
  have hmp := Nat.le_of_dvd (show 0 < p-1 by omega)
    (hr.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one h2))
  cases k with
  | zero => simp at he; omega
  | succ k =>
    let d := p^k*m
    have ed : n = d*p := by rw [he, pow_succ]; unfold d; ring
    refine ⟨ed.symm ▸ dvd_mul_left p d, ?_, ?_⟩
    · intro q hq hqn
      rw [he] at hqn
      rcases hq.dvd_mul.mp hqn with h | h
      · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h)
      · have hm0 : 0 < m := Nat.pos_of_ne_zero (fun e => hm (e.symm ▸ dvd_zero p))
        exact (Nat.le_of_dvd hm0 h).trans (by omega)
    · have hd : 0 < d := by by_contra! h; simp [show d = 0 by omega] at ed; omega
      have hl : d < n := by rw [ed]; exact lt_mul_of_one_lt_right hd hp.one_lt
      have hdiv := divF (show d ∣ n by rw [ed]; exact dvd_mul_right d p) hl
      have hx := Nat.one_lt_two_pow hd.ne'
      have hpd : p ∣ 2^d - 1 := by
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        rw [Nat.cast_sub hx.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
        exact (hr.pow_eq_one_iff_dvd d).mpr (dvd_mul_left m _)
      have hnot : ¬p ∣ 2^d := fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
        omega
      have lte := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hx hpd hnot hp.ne_zero
      rw [← pow_mul, ← ed, one_pow, padicValNat_self] at lte
      have hnz : 2^n - 1 ≠ 0 := by have := Nat.one_lt_two_pow (show n ≠ 0 by omega); omega
      have hv := (padicValNat_dvd_iff_le (p := p) hnz).mp
        (pow_padicValNat_dvd.trans hdiv)
      have hf0 : F n ≠ 0 := by intro e; rw [e,mul_zero] at hdiv; exact hnz (zero_dvd_iff.mp hdiv)
      rw [padicValNat.mul (by omega) hf0, lte] at hv
      omega

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R2.H1 := by
  intro b hb
  let n := 2*b
  have hn : 6 < n := by unfold n; omega
  have hv : 1 < F n := by
    simpa [F] using Polynomial.sub_one_lt_natAbs_cyclotomic_eval
      (show 1 < n by omega) (show (2:ℕ) ≠ 1 by decide)
  have hd : F n ∣ 2^b + 1 := by
    have h := divF (dvd_mul_left b 2) (by omega)
    have hx := Nat.one_lt_two_pow (show b ≠ 0 by omega)
    have e : 2^(2*b) - 1 = (2^b-1)*(2^b+1) := by
      rw [mul_comm 2 b, pow_mul, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, sq]
      omega
    rw [e] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h
  by_contra hno
  have hall (p : ℕ) (hp : p.Prime) (hf : p ∣ F n) :
      3 ≤ p ∧ p ∣ n ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) ∧ padicValNat p (F n) ≤ 1 := by
    have hplus := hf.trans hd
    have h3 : 3 ≤ p := by
      have := hp.two_le
      by_contra! h
      have he : p = 2 := by omega
      subst p
      have := dvd_pow_self 2 (show b ≠ 0 by omega)
      omega
    have hle : p ≤ b := le_of_not_gt fun h =>
      hno ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hplus,by positivity⟩, h⟩
    exact ⟨h3, small hn hp h3 (by unfold n; omega) hf⟩
  obtain ⟨p,hp,hf⟩ := Nat.exists_prime_and_dvd hv.ne'
  obtain ⟨h3,hpn,hmax,hval⟩ := hall p hp hf
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd (show F n ≠ 0 by omega)
    (p := p) (by
      intro q hq hqf
      obtain ⟨_,hqn,hmax',_⟩ := hall q hq hqf
      exact le_antisymm (hmax q hq hqn) (hmax' p hp hpn))
  have : Fact p.Prime := ⟨hp⟩
  have he := (padicValNat_dvd_iff_le (p := p) (show F n ≠ 0 by omega)).mp (dvd_of_eq eq.symm)
  have hle : F n ≤ p := eq.le.trans ((Nat.pow_le_pow_right hp.pos (he.trans hval)).trans (pow_one p).le)
  obtain ⟨d,hdp⟩ := hpn
  rw [mul_comm] at hdp
  have hd2 : 2 ≤ d := by
    have h2 : 2 ∣ d*p := hdp ▸ (show 2 ∣ n from dvd_mul_right 2 b)
    have := (Nat.prime_two.dvd_mul.mp h2).resolve_right (hp.odd_of_ne_two (by omega)).not_two_dvd_nat
    exact Nat.le_of_dvd (by by_contra! h; simp [show d = 0 by omega] at hdp; omega) this
  rw [hdp] at hn hle
  exact (lower h3 hd2 hn hp).not_ge hle
