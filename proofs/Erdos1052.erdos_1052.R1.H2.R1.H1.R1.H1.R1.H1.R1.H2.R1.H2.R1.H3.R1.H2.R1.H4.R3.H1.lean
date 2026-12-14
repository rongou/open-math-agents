import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3
import Mathlib

/-! Proof of Erdos1052 H1 (k ∈ {521, 643, 491, 569}) via Pocklington primality and squarefree contradiction. -/

namespace OMA.PocklingtonH1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := by omega
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := by omega
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (by omega)
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (by omega)
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  unfold powMod
  rw [if_neg (show m ≠ 0 by omega), ← Nat.mod_eq_of_lt (powMod_go_lt m (by omega) (a % m) e 1 hm)]
  have h1 := powMod_go_modEq m (a % m) e 1
  rw [one_mul] at h1
  exact h1.trans ((Nat.mod_modEq a m).pow e)

private lemma dvd_two_pow_add_one_of_powMod {d p : ℕ} (hp : 1 < p)
    (h : powMod 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  rw [powMod_eq 2 d p hp] at h
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h, Nat.mod_eq_of_lt hp, Nat.sub_add_cancel hp.le, Nat.mod_self])

private lemma two_pow_add_one_dvd_of_mod {m d : ℕ} (hmd : m % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1

private def facProd (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

private lemma dvd_facProd_imp_mem (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ facProd L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [facProd] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨hd, List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hr (hL hd (List.mem_cons_self ..))).mp (hr.dvd_of_dvd_pow h1)).symm⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

private lemma prime_of_pocklington (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N)
    (hL : ∀ qe ∈ L, qe.1.Prime)
    (hFdvd : facProd L ∣ N - 1)
    (hF2 : N < facProd L * facProd L)
    (ha1 : powMod a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < powMod a ((N - 1) / qe.1) N ∧
      Nat.gcd (powMod a ((N - 1) / qe.1) N - 1) N = 1) :
    N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < facProd L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  rw [powMod_eq a (N - 1) N hN] at ha1
  have hxpow : x ^ (N - 1) = 1 := by
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← Nat.mod_mod_of_dvd (a ^ (N - 1)) hpN, ha1]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : facProd L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ facProd L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := dvd_facProd_imp_mem L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        rw [Nat.factorization_div hq_dvd_N1, Finsupp.tsub_apply]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq
          rw [hq.factorization_self]
          omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
          omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := powMod a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_eq a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem
        rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        rw [Nat.ModEq, hr_eq, Nat.mod_mod_of_dvd _ hpN]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa [x] using hxdiv)
      exact hp.not_dvd_one (hrg.2 ▸ Nat.dvd_gcd ((Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm) hpN)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private lemma prime_mem_of_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    q ∈ P := by
  rw [E] at hd
  have hc2 : Nat.Coprime q (2 ^ (m + 1)) := ((Nat.coprime_primes hq Nat.prime_two).2 hq2).pow_right _
  have hc3 : Nat.Coprime q (3 ^ e) := ((Nat.coprime_primes hq Nat.prime_three).2 hq3).pow_right _
  have hdP : q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hd
  obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdP
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact heq ▸ hrP

private lemma not_sq_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : q * q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    False := by
  have hqP : q ∈ P := prime_mem_of_dvd_lhs hP E hq hq2 hq3 ((dvd_mul_right q q).trans hsq)
  rw [E] at hsq
  have h2 := (Nat.coprime_primes hq Nat.prime_two).2 hq2
  have h3 := (Nat.coprime_primes hq Nat.prime_three).2 hq3
  have hc2 : Nat.Coprime (q * q) (2 ^ (m + 1)) := (h2.mul_left h2).pow_right _
  have hc3 : Nat.Coprime (q * q) (3 ^ e) := (h3.mul_left h3).pow_right _
  have hdP : q * q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hsq
  rw [← Finset.mul_prod_erase P (fun p => p) hqP] at hdP
  have hdErase : q ∣ ∏ p ∈ P.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hdP
  obtain ⟨r, hrE, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdErase
  have hrP : r ∈ P := Finset.mem_of_mem_erase hrE
  have hrne : r ≠ q := Finset.ne_of_mem_erase hrE
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact hrne heq.symm

private lemma kernel_setup {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = e) (hepos : 0 < e) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let m := padicValNat 2 n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact ⟨hP, E⟩

private lemma pair_dvd_prod {P : Finset ℕ} {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    (a + 1) * (b + 1) ∣ ∏ p ∈ P, (p + 1) := by
  have hsub : ({a, b} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 : ∏ p ∈ ({a, b} : Finset ℕ), (p + 1) = (a + 1) * (b + 1) := by
    rw [Finset.prod_pair hne]
  rw [← h1]
  exact Finset.prod_dvd_prod_of_subset _ P (fun p => p + 1) hsub



private def p_390724993 : ℕ := 390724993
private def facs_390724993 : List (ℕ × ℕ) := [(2, 7), (3, 3), (7, 1), (31, 1), (521, 1)]
private lemma prime_390724993 : Nat.Prime p_390724993 := by
  refine prime_of_pocklington p_390724993 11 facs_390724993 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_390724993, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_390724993, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


private def p_224813 : ℕ := 224813
private def facs_224813 : List (ℕ × ℕ) := [(2, 2), (7, 2), (31, 1), (37, 1)]
private lemma prime_224813 : Nat.Prime p_224813 := by
  refine prime_of_pocklington p_224813 2 facs_224813 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_224813, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_224813, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


private def p_117015713 : ℕ := 117015713
private def facs_117015713 : List (ℕ × ℕ) := [(2, 5), (11, 2), (47, 1), (643, 1)]
private lemma prime_117015713 : Nat.Prime p_117015713 := by
  refine prime_of_pocklington p_117015713 5 facs_117015713 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_117015713, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_117015713, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


private def p_6500873 : ℕ := 6500873
private def facs_6500873 : List (ℕ × ℕ) := [(2, 3), (7, 1), (29, 1), (4003, 1)]
private lemma prime_6500873 : Nat.Prime p_6500873 := by
  refine prime_of_pocklington p_6500873 3 facs_6500873 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_6500873, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_6500873, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


private def p_4951542529 : ℕ := 4951542529
private def facs_4951542529 : List (ℕ × ℕ) := [(2, 8), (3, 3), (491, 1), (1459, 1)]
private lemma prime_4951542529 : Nat.Prime p_4951542529 := by
  refine prime_of_pocklington p_4951542529 13 facs_4951542529 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_4951542529, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_4951542529, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


private def p_1097903 : ℕ := 1097903
private def facs_1097903 : List (ℕ × ℕ) := [(2, 1), (13, 1), (42227, 1)]
private lemma prime_1097903 : Nat.Prime p_1097903 := by
  refine prime_of_pocklington p_1097903 5 facs_1097903 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1097903, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_1097903, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel


private def p_9668448001 : ℕ := 9668448001
private def facs_9668448001 : List (ℕ × ℕ) := [(2, 8), (3, 2), (5, 3), (59, 1), (569, 1)]
private lemma prime_9668448001 : Nat.Prime p_9668448001 := by
  refine prime_of_pocklington p_9668448001 85 facs_9668448001 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_9668448001, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_9668448001, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


private lemma refute_521 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 8336 = 4168) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 4168 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp_dvd : p_390724993 ∣ 2 ^ 4168 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp_P : p_390724993 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_390724993 (by decide) (by decide)
      (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h79 : 79 ∈ P := hmem_succ hp_P (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h224813 : 224813 ∈ P := hmem_succ hp_P prime_224813 (by decide) (by decide) (by decide +kernel)
  have h89 : 89 ∈ P := hmem_succ h224813 (by norm_num) (by decide) (by decide) (by norm_num)
  have h5sq : 5 * 5 ∣ (79 + 1) * (89 + 1) := by norm_num
  have hprod : (79 + 1) * (89 + 1) ∣ ∏ p ∈ P, (p + 1) := pair_dvd_prod h79 h89 (by decide)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    ((h5sq.trans hprod).trans (dvd_mul_left _ _))


private lemma refute_643 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 10288 = 5144) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 5144 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp_dvd : p_117015713 ∣ 2 ^ 5144 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp_P : p_117015713 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_117015713 (by decide) (by decide)
      (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h6500873 : 6500873 ∈ P := hmem_succ hp_P prime_6500873 (by decide) (by decide) (by decide +kernel)
  have h20443 : 20443 ∈ P := hmem_succ h6500873 (by norm_num) (by decide) (by decide) (by norm_num)
  have h19 : 19 ∈ P := hmem_succ h20443 (by norm_num) (by decide) (by decide) (by norm_num)
  have h269 : 269 ∈ P := hmem_succ h20443 (by norm_num) (by decide) (by decide) (by norm_num)
  have h5sq : 5 * 5 ∣ (19 + 1) * (269 + 1) := by norm_num
  have hprod : (19 + 1) * (269 + 1) ∣ ∏ p ∈ P, (p + 1) := pair_dvd_prod h19 h269 (by decide)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    ((h5sq.trans hprod).trans (dvd_mul_left _ _))


private lemma refute_491 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 7856 = 3928) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 3928 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp_dvd : p_4951542529 ∣ 2 ^ 3928 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp_P : p_4951542529 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_4951542529 (by decide) (by decide)
      (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h1097903 : 1097903 ∈ P := hmem_succ hp_P prime_1097903 (by decide) (by decide) (by decide +kernel)
  have h89 : 89 ∈ P := hmem_succ h1097903 (by norm_num) (by decide) (by decide) (by norm_num)
  have h5sq : 5 * 5 ∣ (p_4951542529 + 1) * (89 + 1) := by decide +kernel
  have hprod : (p_4951542529 + 1) * (89 + 1) ∣ ∏ p ∈ P, (p + 1) := pair_dvd_prod hp_P h89 (by decide +kernel)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    ((h5sq.trans hprod).trans (dvd_mul_left _ _))


private lemma refute_569 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 9104 = 4552) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 4552 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp_dvd : p_9668448001 ∣ 2 ^ 4552 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp_P : p_9668448001 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_9668448001 (by decide) (by decide)
      (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h10477 : 10477 ∈ P := hmem_succ hp_P (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    (((show 13 * 13 ∣ 10477 + 1 by norm_num).trans
      (Finset.dvd_prod_of_mem (fun r => r + 1) h10477)).trans (dvd_mul_left _ _))


end OMA.PocklingtonH1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3.H1 := by
  refine ⟨0, fun n h hiff hk => ?_⟩
  rcases hk with ⟨k, hkm, hmod⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
  rcases hkm with rfl | rfl | rfl | rfl
  · exact False.elim (OMA.PocklingtonH1.refute_521 h hiff hmod)
  · exact False.elim (OMA.PocklingtonH1.refute_643 h hiff hmod)
  · exact False.elim (OMA.PocklingtonH1.refute_491 h hiff hmod)
  · exact False.elim (OMA.PocklingtonH1.refute_569 h hiff hmod)
