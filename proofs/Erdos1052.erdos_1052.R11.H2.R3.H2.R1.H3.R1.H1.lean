import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R11.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R11.H2.R3.H2.R1.H3.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep
open Polynomial

lemma growth (p : ℕ) (hp : 5 ≤ p) : 3 * p + 1 < 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

lemma big (p d : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hd : 0 < d)
    (hs : p = 3 → p ∣ d) :
    p < (eval 2 (cyclotomic (d * p) ℤ)).natAbs := by
  have ht := Nat.totient_pos.mpr hd
  have hl := sub_one_pow_totient_le_cyclotomic_eval
    (show (1 : ℝ) < 2 ^ p from one_lt_pow₀ (by norm_num) hp.ne_zero) d
  rw [← expand_eval] at hl
  have hb : (p : ℝ) < eval 2 (cyclotomic (d * p) ℝ) := by
    by_cases h : p ∣ d
    · rw [cyclotomic_expand_eq_cyclotomic hp h] at hl
      have hh : p + 1 < 2 ^ p := by
        clear hp hs h hl
        induction p, h3 using Nat.le_induction with
        | base => decide
        | succ p _ ih => rw [pow_succ]; omega
      have hh' : (p : ℝ) + 1 < 2 ^ p := by exact_mod_cast hh
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
      exact lt_of_lt_of_le (by linarith : (p : ℝ) < 2 ^ p - 1)
        ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 ^ p - 1) ht.ne').trans hl)
    rw [cyclotomic_expand_eq_cyclotomic_mul hp h, eval_mul] at hl
    have h5 : 5 ≤ p := by
      have := mt hs h
      have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      omega
    have hg : (3 : ℝ) * p + 1 < 2 ^ p := by exact_mod_cast growth p h5
    have hu := cyclotomic_eval_le_add_one_pow_totient (show (1 : ℝ) < 2 by norm_num) d
    have hz := sub_one_pow_totient_le_cyclotomic_eval (show (1 : ℝ) < 2 by norm_num) d
    norm_num at hu hz
    by_contra! he
    have hh := mul_le_mul he hu (by linarith) (Nat.cast_nonneg p)
    have hi := pow_lt_pow_left₀ (by linarith : (p : ℝ) * 3 < 2 ^ p - 1)
      (by positivity) ht.ne'
    rw [mul_pow] at hi
    have hj := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (show (1 : ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega)) ht.ne')
      (show (0 : ℝ) ≤ 3 ^ d.totient by positivity)
    exact (hi.trans_le (hl.trans (hh.trans hj))).false
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
  apply lt_of_lt_of_le _ (le_abs_self _)
  simpa using hb.trans_eq (by simpa using
    (cyclotomic.eval_apply (2 : ℤ) (d*p) (Int.castRingHom ℝ)) :
    eval 2 (cyclotomic (d*p) ℝ) = ((eval 2 (cyclotomic (d*p) ℤ) : ℤ) : ℝ))

lemma divide (d p : ℕ) (hd : 0 < d) (hp : 1 < p) :
    eval 2 (cyclotomic (d*p) ℤ) ∣ ∑ i ∈ Finset.range p, ((2:ℤ)^d)^i := by
  have h := eval_dvd (x := (2:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨dvd_mul_right d p, by nlinarith⟩))
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_sub, eval_pow, eval_X,
    eval_one, pow_mul, ← geom_sum_mul ((2:ℤ)^d) p, mul_comm] at h
  exact (mul_dvd_mul_iff_right (sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num : (1:ℤ) < 2) hd.ne').ne')).mp h

lemma simple (d p : ℕ) (hd : 0 < d) (hp : p.Prime) (h2 : ¬ p ∣ 2)
    (hx : (2 : ZMod p)^d = 1) :
    ¬ p^2 ∣ (eval 2 (cyclotomic (d*p) ℤ)).natAbs := by
  have hxy : (p : ℤ) ∣ 2^d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hx]
  have hn : ¬ (p : ℤ) ∣ 2^d :=
    fun h => h2 (hp.dvd_of_dvd_pow (by exact_mod_cast h : p ∣ 2^d))
  have he := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp)
    (hp.odd_of_ne_two (by rintro rfl; exact h2 dvd_rfl)) hxy hn
  simp only [one_pow, mul_one] at he
  intro h
  apply ((emultiplicity_eq_coe (n := 1)).mp (by simpa using he :
    emultiplicity (p:ℤ) (∑ i ∈ Finset.range p, ((2:ℤ)^d)^i) = ((1:ℕ) : ℕ∞))).2
  apply dvd_trans _ (divide d p hd hp.one_lt)
  apply Int.dvd_natAbs.mp
  exact_mod_cast h

lemma bad (n p : ℕ) (hn : 10 < n) (hp : p.Prime)
    (hv : p ∣ (eval 2 (cyclotomic n ℤ)).natAbs) (hle : p ≤ n) :
    p ∣ n ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) ∧
    p < (eval 2 (cyclotomic n ℤ)).natAbs ∧ ¬ p^2 ∣ (eval 2 (cyclotomic n ℤ)).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : IsRoot (cyclotomic n (ZMod p)) ((2:ℕ) : ZMod p) := by
    have h : (p : ℤ) ∣ eval 2 (cyclotomic n ℤ) := Int.dvd_natAbs.mp (by exact_mod_cast hv)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    simpa [IsRoot.def] using (cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod p))).trans h
  have h2 := hp.coprime_iff_not_dvd.mp (coprime_of_root_cyclotomic (by omega : 0 < n) hr).symm
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have : p ≠ 2 := by rintro rfl; exact h2 dvd_rfl
    omega
  let m := n / p ^ n.factorization p
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
  have he : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have : NeZero (m : ZMod p) := NeZero.of_not_dvd (ZMod p) hm
  rw [← he] at hr
  have hu := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr
  have hmle : m < p := by
    have ho := ZMod.orderOf_dvd_card_sub_one
      (show ((2:ℕ) : ZMod p) ≠ 0 from mt (CharP.cast_eq_zero_iff _ _ _).mp h2)
    rw [← hu.eq_orderOf] at ho
    have := Nat.le_of_dvd (by omega : 0 < p - 1) ho
    omega
  have hmax (q : ℕ) (hq : q.Prime) (hq' : q ∣ n) : q ≤ p := by
    rw [← he] at hq'
    rcases hq.dvd_mul.mp hq' with h | h
    · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun e : m = 0 => hm (by rw [e]; exact dvd_zero p))) h).trans hmle.le
  cases hk : n.factorization p with
  | zero => rw [hk, pow_zero, one_mul] at he; omega
  | succ k =>
    rw [hk, pow_succ, mul_right_comm] at he
    let d := p^k * m
    change d * p = n at he
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at he; omega)
    refine ⟨he ▸ dvd_mul_left p d, hmax, ?_⟩
    rw [← he]
    refine ⟨big p d hp hp3 hd ?_, simple d p hd hp h2 ?_⟩
    · intro h
      cases k with
      | zero => simp [d] at he; subst p; omega
      | succ k => exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · change (2 : ZMod p) ^ (p^k * m) = 1
      rw [mul_comm, pow_mul]
      simpa using congrArg (fun x : ZMod p => x ^ (p^k)) hu.pow_eq_one

lemma large (n : ℕ) (hn : 10 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ (eval 2 (cyclotomic n ℤ)).natAbs := by
  let v := (eval 2 (cyclotomic n ℤ)).natAbs
  have hv : 1 < v := by
    simpa [v] using sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < n)
      (by decide : (2:ℕ) ≠ 1)
  obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd hv.ne'
  by_cases h : n < p
  · exact ⟨p,hp,h,hpv⟩
  obtain ⟨hpn,hmax,hlt,hs⟩ := bad n p hn hp hpv (le_of_not_gt h)
  obtain ⟨k,hk⟩ := hpv
  change p < v at hlt
  rw [hk] at hlt
  have hk1 : k ≠ 1 := by intro e; rw [e,mul_one] at hlt; omega
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqv : q ∣ v := by rw [hk]; exact dvd_mul_of_dvd_right hqk _
  refine ⟨q,hq,?_,hqv⟩
  by_contra! hqle
  obtain ⟨hqn,hmax',_⟩ := bad n q hn hq hqv hqle
  have he := le_antisymm (hmax q hq hqn) (hmax' p hp hpn)
  subst q
  apply hs
  change p^2 ∣ v
  rw [hk, sq]
  exact mul_dvd_mul_left p hqk

end OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1_H3_R1.H1 := by
  intro a ha
  obtain ⟨p,hp,hlt,hd⟩ := OMA.AuxStep.large (a*2) (by omega)
  refine ⟨p,hp,by omega,?_⟩
  have h := OMA.AuxStep.divide a 2 (by omega) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h
  have hi := (Int.dvd_natAbs.mp (by exact_mod_cast hd :
    (p:ℤ) ∣ (Polynomial.eval 2 (Polynomial.cyclotomic (a*2) ℤ)).natAbs)).trans h
  exact_mod_cast hi
