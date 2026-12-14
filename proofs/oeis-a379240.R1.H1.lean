import OMAReductions.R_oeis_a379240_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_oeis_a379240_R1_H1

open OMA.S_oeis_a379240 Finset

private lemma pr_prime (k : ℕ) : (pr k).Prime :=
  Nat.prime_nth_prime k

private lemma pr_strictMono : StrictMono pr :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pr_count {p : ℕ} (hp : p.Prime) : pr (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

private lemma count_le_of_mem {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    Nat.count Nat.Prime p ≤ n := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hid : Nat.count Nat.Prime p ≤ pr (Nat.count Nat.Prime p) :=
    pr_strictMono.id_le _
  rw [pr_count hp'] at hid
  exact hid.trans (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))

private lemma P_zero : P 0 = 1 := by
  simp [P]

private lemma P_succ (k : ℕ) : P (k + 1) = P k * pr k := by
  simp [P, Finset.prod_range_succ]

private lemma P_pos (k : ℕ) : 0 < P k := by
  unfold P
  exact Finset.prod_pos fun i _ => (pr_prime i).pos

private lemma P_dvd_P {k i : ℕ} (hki : k ≤ i) : P k ∣ P i := by
  induction i, hki using Nat.le_induction with
  | base => exact dvd_rfl
  | succ i _ ih =>
    rw [P_succ]
    exact dvd_mul_of_dvd_left ih _

private lemma two_pow_le_P (k : ℕ) : 2 ^ k ≤ P k := by
  induction k with
  | zero => simp [P_zero]
  | succ k ih =>
    rw [pow_succ, P_succ]
    exact Nat.mul_le_mul ih (pr_prime k).two_le

private lemma lt_P_of_le {m k : ℕ} (hm : m < k) : m < P k :=
  lt_of_lt_of_le (lt_of_lt_of_le hm (Nat.lt_two_pow_self (n := k)).le) (two_pow_le_P k)

private lemma P_mono : Monotone P := by
  intro a b hab
  exact Nat.le_of_dvd (P_pos b) (P_dvd_P hab)

private lemma pr_succ_le_two_mul (k : ℕ) : pr (k + 1) ≤ 2 * pr k := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.bertrand (pr k) (pr_prime k).ne_zero
  have hcnt : k < Nat.count Nat.Prime q := by
    rw [← pr_strictMono.lt_iff_lt, pr_count hq]
    exact hlt
  have hle_nth : pr (k + 1) ≤ pr (Nat.count Nat.Prime q) :=
    pr_strictMono.monotone (Nat.succ_le_of_lt hcnt)
  rw [pr_count hq] at hle_nth
  exact hle_nth.trans hle

private lemma pr_succ_lt_pow_self (k : ℕ) : pr (k + 1) < pr k ^ pr k := by
  have hle2 := pr_succ_le_two_mul k
  have hp2 : 2 ≤ pr k := (pr_prime k).two_le
  rcases eq_or_lt_of_le hp2 with h2 | h3
  · have hk0 : k = 0 := by
      by_contra hne
      have h0 : 0 < k := Nat.pos_of_ne_zero hne
      have hlt : pr 0 < pr k := pr_strictMono h0
      have hp0 : pr 0 = 2 := Nat.nth_prime_zero_eq_two
      omega
    subst hk0
    have hp0 : pr 0 = 2 := Nat.nth_prime_zero_eq_two
    have hp1 : pr 1 = 3 := Nat.nth_prime_one_eq_three
    rw [hp0, hp1]
    decide
  · have hpow3 : pr k ^ 3 ≤ pr k ^ pr k := Nat.pow_le_pow_right (by omega) h3
    have hmul : 2 * pr k < pr k ^ 3 := by
      have : pr k ^ 3 = pr k * (pr k * pr k) := by ring
      nlinarith
    omega

private lemma prefix_sum_lt_P (k : ℕ) (c : ℕ → ℕ) (hc : ∀ i < k, c i < pr i) :
    ∑ i ∈ Finset.range k, c i * P i < P k := by
  induction k with
  | zero => simp [P_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, P_succ]
    have h1 := ih fun i hi => hc i (Nat.lt_succ_of_lt hi)
    have h2 : c k ≤ pr k - 1 := Nat.le_pred_of_lt (hc k (Nat.lt_succ_self k))
    have h3 : c k * P k ≤ (pr k - 1) * P k := Nat.mul_le_mul_right (P k) h2
    have h4 : (pr k - 1) * P k + P k = P k * pr k := by
      have hp1 : 1 ≤ pr k := (pr_prime k).one_le
      calc (pr k - 1) * P k + P k = (pr k - 1 + 1) * P k := by ring
        _ = pr k * P k := by rw [Nat.sub_add_cancel hp1]
        _ = P k * pr k := mul_comm _ _
    omega

private lemma suffix_sum_dvd_P (K k : ℕ) (c : ℕ → ℕ) :
    P (k + 1) ∣ ∑ i ∈ Finset.range K, if k + 1 ≤ i then c i * P i else 0 := by
  refine Finset.dvd_sum fun i _ => ?_
  split_ifs with hi
  · exact dvd_mul_of_dvd_right (P_dvd_P hi) _
  · exact dvd_zero _

private lemma A276086_eq_prod_of_lt (K m : ℕ) (c : ℕ → ℕ)
    (hm : m = ∑ i ∈ Finset.range K, c i * P i)
    (hmK : m < P K)
    (hc : ∀ i ∈ Finset.range K, c i < pr i) :
    A276086 m = ∏ i ∈ Finset.range K, pr i ^ c i := by
  have hdigit : ∀ k ∈ Finset.range K, (m / P k) % pr k = c k := by
    intro k hk
    have hkK : k < K := Finset.mem_range.mp hk
    have hck : c k < pr k := hc k hk
    let A := ∑ i ∈ Finset.range k, c i * P i
    let B := ∑ i ∈ Finset.range K, if k + 1 ≤ i then c i * P i else 0
    have hsplit : m = A + c k * P k + B := by
      rw [hm]
      have hsing : c k * P k = ∑ i ∈ Finset.range K, if i = k then c i * P i else 0 := by
        rw [Finset.sum_ite_eq', if_pos hk]
      have h1 : ∑ i ∈ Finset.range K, c i * P i =
          (∑ i ∈ Finset.range K, if i < k then c i * P i else 0) +
          (∑ i ∈ Finset.range K, if i = k then c i * P i else 0) +
          (∑ i ∈ Finset.range K, if k + 1 ≤ i then c i * P i else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i < k
        · have hne : i ≠ k := hlt.ne
          have hnge : ¬ k + 1 ≤ i := by omega
          simp [hlt, hne, hnge]
        · by_cases heq : i = k
          · subst heq
            simp
          · have hge : k + 1 ≤ i := by omega
            simp [hlt, heq, hge]
      have hA : ∑ i ∈ Finset.range K, (if i < k then c i * P i else 0) = A := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range K).filter (· < k) = Finset.range k := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hf]
      rw [h1, hA, ← hsing]
    have hA_lt : A < P k := prefix_sum_lt_P k c fun i hi => hc i (Finset.mem_range.mpr (hi.trans hkK))
    have hB_dvd : P (k + 1) ∣ B := suffix_sum_dvd_P K k c
    obtain ⟨q, hq⟩ := hB_dvd
    have hB_eq : B = (pr k * q) * P k := by
      rw [hq, P_succ]
      ring
    have hm_eq : m = A + P k * (c k + pr k * q) := by
      rw [hsplit, hB_eq]
      ring
    have hdiv : m / P k = c k + pr k * q := by
      rw [hm_eq, Nat.add_mul_div_left _ _ (P_pos k), Nat.div_eq_of_lt hA_lt, zero_add]
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hck]
  have hvanish : ∀ k : ℕ, K ≤ k → (m / P k) % pr k = 0 := by
    intro k hk
    have hle : P K ≤ P k := P_mono hk
    have hm_lt : m < P k := lt_of_lt_of_le hmK hle
    rw [Nat.div_eq_of_lt hm_lt, Nat.zero_mod]
  unfold A276086
  by_cases hKm : K ≤ m + 1
  · rw [← Finset.prod_range_mul_prod_Ico _ hKm]
    have h1 : ∏ k ∈ Finset.range K, pr k ^ ((m / P k) % pr k) =
        ∏ k ∈ Finset.range K, pr k ^ c k :=
      Finset.prod_congr rfl fun k hk => by rw [hdigit k hk]
    have h2 : ∏ k ∈ Finset.Ico K (m + 1), pr k ^ ((m / P k) % pr k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        rw [hvanish k (Finset.mem_Ico.mp hk).1, pow_zero]
    rw [h1, h2, mul_one]
  · have hmK' : m + 1 ≤ K := by omega
    rw [← Finset.prod_range_mul_prod_Ico _ hmK']
    have h1 : ∏ k ∈ Finset.range (m + 1), pr k ^ ((m / P k) % pr k) =
        ∏ k ∈ Finset.range (m + 1), pr k ^ c k :=
      Finset.prod_congr rfl fun k hk => by
        rw [hdigit k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmK'))]
    have hc_zero : ∀ k ∈ Finset.Ico (m + 1) K, c k = 0 := by
      intro k hk
      have hkm : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkK : k < K := (Finset.mem_Ico.mp hk).2
      have hPk : m < P k := lt_P_of_le hkm
      by_contra hne
      have hpos : 1 ≤ c k := Nat.pos_of_ne_zero hne
      have hle1 : P k ≤ c k * P k := Nat.le_mul_of_pos_left (P k) hpos
      have hle2 : c k * P k ≤ m := by
        rw [hm]
        exact Finset.single_le_sum (f := fun i => c i * P i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hkK)
      omega
    have h2 : ∏ k ∈ Finset.Ico (m + 1) K, pr k ^ c k = 1 :=
      Finset.prod_eq_one fun k hk => by rw [hc_zero k hk, pow_zero]
    rw [h1, h2, mul_one]

private lemma prod_carry_lt {K k : ℕ} (hk1 : k + 1 < K) (c : ℕ → ℕ) (hc : pr k ≤ c k) :
    let c' : ℕ → ℕ := fun i => if i = k then c k - pr k else if i = k + 1 then c (k + 1) + 1 else c i
    ∏ i ∈ Finset.range K, pr i ^ c' i < ∏ i ∈ Finset.range K, pr i ^ c i := by
  intro c'
  have hk : k ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hk1_mem : k + 1 ∈ Finset.range K := Finset.mem_range.mpr hk1
  have hk1_er : k + 1 ∈ (Finset.range K).erase k :=
    Finset.mem_erase.mpr ⟨by omega, hk1_mem⟩
  let R := ((Finset.range K).erase k).erase (k + 1)
  have hprod_eq (f : ℕ → ℕ) :
      ∏ i ∈ Finset.range K, pr i ^ f i =
        pr k ^ f k * pr (k + 1) ^ f (k + 1) * ∏ i ∈ R, pr i ^ f i := by
    rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk1_er, mul_assoc]
  rw [hprod_eq c', hprod_eq c]
  have hrest : ∏ i ∈ R, pr i ^ c' i = ∏ i ∈ R, pr i ^ c i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : i ≠ k + 1 := (Finset.mem_erase.mp hi).1
    have h2 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [c', h1, h2]
  rw [hrest]
  have hR_pos : 0 < ∏ i ∈ R, pr i ^ c i :=
    Finset.prod_pos fun i _ => pow_pos (pr_prime i).pos _
  refine Nat.mul_lt_mul_of_pos_right ?_ hR_pos
  have hc'k : c' k = c k - pr k := by simp [c']
  have hc'k1 : c' (k + 1) = c (k + 1) + 1 := by simp [c']
  rw [hc'k, hc'k1]
  have hpow_k : pr k ^ c k = pr k ^ (c k - pr k) * pr k ^ pr k := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  have hpow_k1 : pr (k + 1) ^ (c (k + 1) + 1) = pr (k + 1) ^ c (k + 1) * pr (k + 1) := by
    rw [pow_succ]
  rw [hpow_k, hpow_k1]
  have hpos1 : 0 < pr k ^ (c k - pr k) := pow_pos (pr_prime k).pos _
  have hpos2 : 0 < pr (k + 1) ^ c (k + 1) := pow_pos (pr_prime (k + 1)).pos _
  have hlt : pr (k + 1) < pr k ^ pr k := pr_succ_lt_pow_self k
  calc pr k ^ (c k - pr k) * (pr (k + 1) ^ c (k + 1) * pr (k + 1))
      = (pr k ^ (c k - pr k) * pr (k + 1) ^ c (k + 1)) * pr (k + 1) := by ring
    _ < (pr k ^ (c k - pr k) * pr (k + 1) ^ c (k + 1)) * pr k ^ pr k :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hpos1 hpos2)
    _ = pr k ^ (c k - pr k) * pr k ^ pr k * pr (k + 1) ^ c (k + 1) := by ring

private lemma primorial_canon_aux (S K m : ℕ) :
    ∀ c : ℕ → ℕ, ∑ i ∈ Finset.range K, c i = S →
      m = ∑ i ∈ Finset.range K, c i * P i →
      m < P K →
      A276086 m ≤ ∏ i ∈ Finset.range K, pr i ^ c i ∧
      ((∃ k ∈ Finset.range K, pr k ≤ c k) →
        A276086 m < ∏ i ∈ Finset.range K, pr i ^ c i) := by
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro c hS hm hmK
    by_cases hcarry : ∃ k ∈ Finset.range K, pr k ≤ c k
    · obtain ⟨k, hk, hck⟩ := hcarry
      have hk1 : k + 1 < K := by
        have hle1 : P (k + 1) ≤ c k * P k := by
          rw [P_succ, mul_comm]
          exact Nat.mul_le_mul_right (P k) hck
        have hle2 : c k * P k ≤ m := by
          rw [hm]
          exact Finset.single_le_sum (f := fun i => c i * P i) (fun _ _ => Nat.zero_le _) hk
        have hltP : P (k + 1) < P K := lt_of_le_of_lt (hle1.trans hle2) hmK
        by_contra hge
        have hleP : P K ≤ P (k + 1) := P_mono (by omega)
        omega
      let c' : ℕ → ℕ := fun i => if i = k then c k - pr k else if i = k + 1 then c (k + 1) + 1 else c i
      have hk1_mem : k + 1 ∈ Finset.range K := Finset.mem_range.mpr hk1
      have hS' : ∑ i ∈ Finset.range K, c' i < S := by
        rw [← hS]
        have hk1_er : k + 1 ∈ (Finset.range K).erase k := Finset.mem_erase.mpr ⟨by omega, hk1_mem⟩
        let R := ((Finset.range K).erase k).erase (k + 1)
        have hsum_eq (f : ℕ → ℕ) :
            ∑ i ∈ Finset.range K, f i = f k + f (k + 1) + ∑ i ∈ R, f i := by
          rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk1_er, add_assoc]
        rw [hsum_eq c', hsum_eq c]
        have hrest : ∑ i ∈ R, c' i = ∑ i ∈ R, c i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 : i ≠ k + 1 := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [c', h1, h2]
        rw [hrest]
        have hc'k : c' k = c k - pr k := by simp [c']
        have hc'k1 : c' (k + 1) = c (k + 1) + 1 := by simp [c']
        rw [hc'k, hc'k1]
        have hp2 := (pr_prime k).two_le
        omega
      have hm' : m = ∑ i ∈ Finset.range K, c' i * P i := by
        rw [hm]
        have hk1_er : k + 1 ∈ (Finset.range K).erase k := Finset.mem_erase.mpr ⟨by omega, hk1_mem⟩
        let R := ((Finset.range K).erase k).erase (k + 1)
        have hsum_eq (f : ℕ → ℕ) :
            ∑ i ∈ Finset.range K, f i * P i =
              f k * P k + f (k + 1) * P (k + 1) + ∑ i ∈ R, f i * P i := by
          rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk1_er, add_assoc]
        rw [hsum_eq c', hsum_eq c]
        have hrest : ∑ i ∈ R, c' i * P i = ∑ i ∈ R, c i * P i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 : i ≠ k + 1 := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [c', h1, h2]
        rw [hrest]
        have hc'k : c' k = c k - pr k := by simp [c']
        have hc'k1 : c' (k + 1) = c (k + 1) + 1 := by simp [c']
        rw [hc'k, hc'k1, P_succ]
        have hsub : (c k - pr k) * P k + (c (k + 1) + 1) * (P k * pr k) =
            c k * P k + c (k + 1) * (P k * pr k) := by
          calc (c k - pr k) * P k + (c (k + 1) + 1) * (P k * pr k)
              = (c k - pr k) * P k + pr k * P k + c (k + 1) * (P k * pr k) := by ring
            _ = ((c k - pr k) + pr k) * P k + c (k + 1) * (P k * pr k) := by ring
            _ = c k * P k + c (k + 1) * (P k * pr k) := by rw [Nat.sub_add_cancel hck]
        rw [hsub]
      have hrec := (ih (∑ i ∈ Finset.range K, c' i) hS' c' rfl hm' hmK).1
      have hlt := prod_carry_lt hk1 c hck
      have hstrict : A276086 m < ∏ i ∈ Finset.range K, pr i ^ c i := lt_of_le_of_lt hrec hlt
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · push Not at hcarry
      have heq := A276086_eq_prod_of_lt K m c hm hmK hcarry
      exact ⟨heq.le, fun ⟨k, hk, hge⟩ => absurd (hcarry k hk) (not_lt_of_ge hge)⟩

end OMA.P_oeis_a379240_R1_H1

theorem OMA.solution : OMA.R_oeis_a379240_R1.H1 := by
  intro n hn
  open OMA.S_oeis_a379240 OMA.P_oeis_a379240_R1_H1 in
  have hn0 : n ≠ 0 := by omega
  let K := n + A276085 n + 2
  let e : ℕ → ℕ := fun k => n.factorization (pr k)
  have hinj : ∀ p ∈ n.primeFactors, Nat.count Nat.Prime p ∈ Finset.range K := by
    intro p hp
    exact Finset.mem_range.mpr (by have := count_le_of_mem hn hp; omega)
  have hbij_prod : n = ∏ k ∈ Finset.range K, pr k ^ e k := by
    have hcongr : n = ∏ p ∈ n.primeFactors, pr (Nat.count Nat.Prime p) ^ e (Nat.count Nat.Prime p) := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
      refine Finset.prod_congr rfl fun p hp => ?_
      dsimp [e]
      rw [pr_count (Nat.prime_of_mem_primeFactors hp)]
    have himg : ∏ k ∈ n.primeFactors.image (Nat.count Nat.Prime), pr k ^ e k =
        ∏ p ∈ n.primeFactors, pr (Nat.count Nat.Prime p) ^ e (Nat.count Nat.Prime p) := by
      refine Finset.prod_image fun a ha b hb hab => ?_
      have ha' := Nat.prime_of_mem_primeFactors ha
      have hb' := Nat.prime_of_mem_primeFactors hb
      have heq := congrArg pr hab
      rwa [pr_count ha', pr_count hb'] at heq
    have hsub : n.primeFactors.image (Nat.count Nat.Prime) ⊆ Finset.range K := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact hinj p hp
    rw [hcongr, ← himg, ← Finset.prod_subset hsub]
    intro k _ hknot
    have hzero : n.factorization (pr k) = 0 := by
      by_contra hne
      have hmem : pr k ∈ n.primeFactors :=
        (pr_prime k).mem_primeFactors ((pr_prime k).dvd_iff_one_le_factorization hn0 |>.mpr
          (Nat.pos_of_ne_zero hne)) hn0
      apply hknot
      refine Finset.mem_image.mpr ⟨pr k, hmem, ?_⟩
      exact pr_strictMono.injective (pr_count (pr_prime k))
    simp [e, hzero]
  have hbij_sum : A276085 n = ∑ k ∈ Finset.range K, e k * P k := by
    unfold A276085
    have hcongr : ∑ p ∈ n.primeFactors, n.factorization p * P (Nat.count Nat.Prime p) =
        ∑ p ∈ n.primeFactors, e (Nat.count Nat.Prime p) * P (Nat.count Nat.Prime p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp [e]
      rw [pr_count (Nat.prime_of_mem_primeFactors hp)]
    have himg : ∑ k ∈ n.primeFactors.image (Nat.count Nat.Prime), e k * P k =
        ∑ p ∈ n.primeFactors, e (Nat.count Nat.Prime p) * P (Nat.count Nat.Prime p) := by
      refine Finset.sum_image fun a ha b hb hab => ?_
      have ha' := Nat.prime_of_mem_primeFactors ha
      have hb' := Nat.prime_of_mem_primeFactors hb
      have heq := congrArg pr hab
      rwa [pr_count ha', pr_count hb'] at heq
    have hsub : n.primeFactors.image (Nat.count Nat.Prime) ⊆ Finset.range K := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact hinj p hp
    rw [hcongr, ← himg, ← Finset.sum_subset hsub]
    intro k _ hknot
    have hzero : n.factorization (pr k) = 0 := by
      by_contra hne
      have hmem : pr k ∈ n.primeFactors :=
        (pr_prime k).mem_primeFactors ((pr_prime k).dvd_iff_one_le_factorization hn0 |>.mpr
          (Nat.pos_of_ne_zero hne)) hn0
      apply hknot
      refine Finset.mem_image.mpr ⟨pr k, hmem, ?_⟩
      exact pr_strictMono.injective (pr_count (pr_prime k))
    simp [e, hzero]
  have hmK : A276085 n < P K := lt_P_of_le (by omega)
  constructor
  · intro hz
    by_contra hnot
    unfold InA048103 at hnot
    push Not at hnot
    obtain ⟨p, hp, hle⟩ := hnot
    have hlt := (primorial_canon_aux (∑ i ∈ Finset.range K, e i) K (A276085 n) e rfl hbij_sum hmK).2
      ⟨Nat.count Nat.Prime p, hinj p hp, by
        simpa [e, pr_count (Nat.prime_of_mem_primeFactors hp)] using hle⟩
    rw [← hbij_prod] at hlt
    unfold A376418 at hz
    omega
  · intro hin
    have hlt : ∀ k ∈ Finset.range K, e k < pr k := by
      intro k _
      by_cases hmem : pr k ∈ n.primeFactors
      · exact hin (pr k) hmem
      · have hzero : n.factorization (pr k) = 0 := by
          by_contra hne
          exact hmem ((pr_prime k).mem_primeFactors
            ((pr_prime k).dvd_iff_one_le_factorization hn0 |>.mpr (Nat.pos_of_ne_zero hne)) hn0)
        simpa [e, hzero] using (pr_prime k).pos
    have heq := A276086_eq_prod_of_lt K (A276085 n) e hbij_sum hmK hlt
    rw [← hbij_prod] at heq
    unfold A376418
    omega
