import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1,
-- solved in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean (LTS 4f38022). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)

/-! Proof of Erdos1052 leaf via Pocklington primality and squarefree contradiction. -/

namespace OMA.Pocklington488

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
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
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
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private lemma dvd_two_pow_add_one_of_powMod {d p : ℕ} (hp : 1 < p)
    (h : powMod 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  have hmod : 2 ^ d % p = p - 1 := by rwa [← powMod_eq 2 d p hp]
  have h1 : (2 ^ d + 1) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : p - 1 + 1 % p = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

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
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have heq : hd.1 = r := ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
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
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← powMod_eq a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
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
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]
          rfl
        rw [hfac_div]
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
        have h1 : r % p = a ^ ((N - 1) / q) % p := by
          rw [hr_eq]
          exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [x] using hxdiv
        have h3 : a ^ ((N - 1) / q) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        exact h1.trans h3
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private lemma prime_mem_of_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    q ∈ P := by
  rw [E] at hd
  have hc2 : Nat.Coprime q (2 ^ (m + 1)) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _
  have hc3 : Nat.Coprime q (3 ^ e) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).pow_right _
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
  have hc2 : Nat.Coprime (q * q) (2 ^ (m + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).pow_right _
  have hc3 : Nat.Coprime (q * q) (3 ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))).pow_right _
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


private def p_10272247 : ℕ := 10272247
private def facs_10272247 : List (ℕ × ℕ) := [(2, 1), (3, 1), (83, 1), (20627, 1)]
private lemma prime_10272247 : Nat.Prime p_10272247 := by
  refine prime_of_pocklington p_10272247 3 facs_10272247 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_10272247, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_10272247, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_41088989 : ℕ := 41088989
private def facs_41088989 : List (ℕ × ℕ) := [(2, 2), (10272247, 1)]
private lemma prime_41088989 : Nat.Prime p_41088989 := by
  refine prime_of_pocklington p_41088989 2 facs_41088989 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_41088989, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_10272247
  · intro qe h
    simp only [facs_41088989, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_23913791599 : ℕ := 23913791599
private def facs_23913791599 : List (ℕ × ℕ) := [(2, 1), (3, 1), (97, 1), (41088989, 1)]
private lemma prime_23913791599 : Nat.Prime p_23913791599 := by
  refine prime_of_pocklington p_23913791599 3 facs_23913791599 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_23913791599, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41088989
  · intro qe h
    simp only [facs_23913791599, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_30003977429 : ℕ := 30003977429
private def facs_30003977429 : List (ℕ × ℕ) := [(2, 2), (107, 1), (1051, 1)]
private lemma prime_30003977429 : Nat.Prime p_30003977429 := by
  refine prime_of_pocklington p_30003977429 2 facs_30003977429 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_30003977429, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_30003977429, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_11795239 : ℕ := 11795239
private def facs_11795239 : List (ℕ × ℕ) := [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1)]
private lemma prime_11795239 : Nat.Prime p_11795239 := by
  refine prime_of_pocklington p_11795239 6 facs_11795239 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_11795239, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_11795239, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_39654649898881 : ℕ := 39654649898881
private def facs_39654649898881 : List (ℕ × ℕ) := [(2, 7), (3, 1), (5, 1), (17, 1), (103, 1), (11795239, 1)]
private lemma prime_39654649898881 : Nat.Prime p_39654649898881 := by
  refine prime_of_pocklington p_39654649898881 11 facs_39654649898881 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_39654649898881, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11795239
  · intro qe h
    simp only [facs_39654649898881, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_406910649418155548474076559 : ℕ := 406910649418155548474076559
private def facs_406910649418155548474076559 : List (ℕ × ℕ) := [(2, 1), (3, 2), (19, 1), (30003977429, 1), (39654649898881, 1)]
private lemma prime_406910649418155548474076559 : Nat.Prime p_406910649418155548474076559 := by
  refine prime_of_pocklington p_406910649418155548474076559 3 facs_406910649418155548474076559 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_406910649418155548474076559, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30003977429
    · exact prime_39654649898881
  · intro qe h
    simp only [facs_406910649418155548474076559, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_1035817877926014488587133818491976759389034764353 : ℕ := 1035817877926014488587133818491976759389034764353
private def facs_1035817877926014488587133818491976759389034764353 : List (ℕ × ℕ) := [(2, 6), (23, 1), (29, 1), (61, 1), (40879, 1), (23913791599, 1), (406910649418155548474076559, 1)]
private lemma prime_1035817877926014488587133818491976759389034764353 : Nat.Prime p_1035817877926014488587133818491976759389034764353 := by
  refine prime_of_pocklington p_1035817877926014488587133818491976759389034764353 3 facs_1035817877926014488587133818491976759389034764353 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1035817877926014488587133818491976759389034764353, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23913791599
    · exact prime_406910649418155548474076559
  · intro qe h
    simp only [facs_1035817877926014488587133818491976759389034764353, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_29039512946627 : ℕ := 29039512946627
private def facs_29039512946627 : List (ℕ × ℕ) := [(2, 1), (7, 1), (13, 2), (7043, 1)]
private lemma prime_29039512946627 : Nat.Prime p_29039512946627 := by
  refine prime_of_pocklington p_29039512946627 2 facs_29039512946627 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_29039512946627, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_29039512946627, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_34905874893880942231853 : ℕ := 34905874893880942231853
private def facs_34905874893880942231853 : List (ℕ × ℕ) := [(2, 2), (11, 1), (13, 1), (20327, 1), (22739, 1)]
private lemma prime_34905874893880942231853 : Nat.Prime p_34905874893880942231853 := by
  refine prime_of_pocklington p_34905874893880942231853 2 facs_34905874893880942231853 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_34905874893880942231853, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_34905874893880942231853, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_981624360245576690649742817048370330199387 : ℕ := 981624360245576690649742817048370330199387
private def facs_981624360245576690649742817048370330199387 : List (ℕ × ℕ) := [(2, 1), (3, 1), (103, 1), (1567, 1), (29039512946627, 1), (34905874893880942231853, 1)]
private lemma prime_981624360245576690649742817048370330199387 : Nat.Prime p_981624360245576690649742817048370330199387 := by
  refine prime_of_pocklington p_981624360245576690649742817048370330199387 2 facs_981624360245576690649742817048370330199387 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_981624360245576690649742817048370330199387, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29039512946627
    · exact prime_34905874893880942231853
  · intro qe h
    simp only [facs_981624360245576690649742817048370330199387, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_151170151477818810360060393825449030850705599 : ℕ := 151170151477818810360060393825449030850705599
private def facs_151170151477818810360060393825449030850705599 : List (ℕ × ℕ) := [(2, 1), (7, 1), (11, 1), (981624360245576690649742817048370330199387, 1)]
private lemma prime_151170151477818810360060393825449030850705599 : Nat.Prime p_151170151477818810360060393825449030850705599 := by
  refine prime_of_pocklington p_151170151477818810360060393825449030850705599 11 facs_151170151477818810360060393825449030850705599 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_151170151477818810360060393825449030850705599, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_981624360245576690649742817048370330199387
  · intro qe h
    simp only [facs_151170151477818810360060393825449030850705599, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_172636312987669081431188969748662793231505794059 : ℕ := 172636312987669081431188969748662793231505794059
private def facs_172636312987669081431188969748662793231505794059 : List (ℕ × ℕ) := [(2, 1), (571, 1), (151170151477818810360060393825449030850705599, 1)]
private lemma prime_172636312987669081431188969748662793231505794059 : Nat.Prime p_172636312987669081431188969748662793231505794059 := by
  refine prime_of_pocklington p_172636312987669081431188969748662793231505794059 2 facs_172636312987669081431188969748662793231505794059 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_172636312987669081431188969748662793231505794059, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_151170151477818810360060393825449030850705599
  · intro qe h
    simp only [facs_172636312987669081431188969748662793231505794059, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_2030299 : ℕ := 2030299
private def facs_2030299 : List (ℕ × ℕ) := [(2, 1), (3, 1), (338383, 1)]
private lemma prime_2030299 : Nat.Prime p_2030299 := by
  refine prime_of_pocklington p_2030299 2 facs_2030299 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2030299, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_2030299, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_128729044789 : ℕ := 128729044789
private def facs_128729044789 : List (ℕ × ℕ) := [(2, 2), (3, 1), (43, 1), (1723, 1)]
private lemma prime_128729044789 : Nat.Prime p_128729044789 := by
  refine prime_of_pocklington p_128729044789 2 facs_128729044789 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_128729044789, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_128729044789, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_1544748537469 : ℕ := 1544748537469
private def facs_1544748537469 : List (ℕ × ℕ) := [(2, 2), (3, 1), (128729044789, 1)]
private lemma prime_1544748537469 : Nat.Prime p_1544748537469 := by
  refine prime_of_pocklington p_1544748537469 2 facs_1544748537469 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1544748537469, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_128729044789
  · intro qe h
    simp only [facs_1544748537469, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_397523845063 : ℕ := 397523845063
private def facs_397523845063 : List (ℕ × ℕ) := [(2, 1), (3, 2), (173, 1), (521, 1)]
private lemma prime_397523845063 : Nat.Prime p_397523845063 := by
  refine prime_of_pocklington p_397523845063 5 facs_397523845063 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_397523845063, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_397523845063, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_50781286063727873 : ℕ := 50781286063727873
private def facs_50781286063727873 : List (ℕ × ℕ) := [(2, 8), (499, 1), (397523845063, 1)]
private lemma prime_50781286063727873 : Nat.Prime p_50781286063727873 := by
  refine prime_of_pocklington p_50781286063727873 3 facs_50781286063727873 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_50781286063727873, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_397523845063
  · intro qe h
    simp only [facs_50781286063727873, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_2628107 : ℕ := 2628107
private def facs_2628107 : List (ℕ × ℕ) := [(2, 1), (13, 1), (101081, 1)]
private lemma prime_2628107 : Nat.Prime p_2628107 := by
  refine prime_of_pocklington p_2628107 2 facs_2628107 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2628107, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_2628107, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_159342127411 : ℕ := 159342127411
private def facs_159342127411 : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (43, 1), (47, 1), (2628107, 1)]
private lemma prime_159342127411 : Nat.Prime p_159342127411 := by
  refine prime_of_pocklington p_159342127411 2 facs_159342127411 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_159342127411, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2628107
  · intro qe h
    simp only [facs_159342127411, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_439465587399539 : ℕ := 439465587399539
private def facs_439465587399539 : List (ℕ × ℕ) := [(2, 1), (7, 1), (197, 1), (159342127411, 1)]
private lemma prime_439465587399539 : Nat.Prime p_439465587399539 := by
  refine prime_of_pocklington p_439465587399539 6 facs_439465587399539 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_439465587399539, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_159342127411
  · intro qe h
    simp only [facs_439465587399539, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_1051271418580174672049443 : ℕ := 1051271418580174672049443
private def facs_1051271418580174672049443 : List (ℕ × ℕ) := [(2, 1), (3, 1), (7, 1), (13, 1), (1373, 1), (3191, 1), (439465587399539, 1)]
private lemma prime_1051271418580174672049443 : Nat.Prime p_1051271418580174672049443 := by
  refine prime_of_pocklington p_1051271418580174672049443 2 facs_1051271418580174672049443 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1051271418580174672049443, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_439465587399539
  · intro qe h
    simp only [facs_1051271418580174672049443, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 : ℕ := 3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817
private def facs_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 : List (ℕ × ℕ) := [(2, 6), (61, 1), (10559, 1), (66949, 1), (2030299, 1), (1544748537469, 1), (50781286063727873, 1), (1051271418580174672049443, 1)]
private lemma prime_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 : Nat.Prime p_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 := by
  refine prime_of_pocklington p_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 3 facs_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2030299
    · exact prime_1544748537469
    · exact prime_50781286063727873
    · exact prime_1051271418580174672049443
  · intro qe h
    simp only [facs_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private lemma refute_488 {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = e) (hepos : 0 < e)
    (hmod : padicValNat 2 n % 976 = 488) : False := by
  obtain ⟨hP, E⟩ := kernel_setup h hiff he hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 488 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp49_dvd : p_1035817877926014488587133818491976759389034764353 ∣ 2 ^ 488 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp97_dvd : p_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 ∣ 2 ^ 488 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp49_P : p_1035817877926014488587133818491976759389034764353 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_1035817877926014488587133818491976759389034764353 (by decide) (by decide)
      (((hp49_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have hp97_P : p_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817 (by decide) (by decide)
      (((hp97_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have hp48_P : p_172636312987669081431188969748662793231505794059 ∈ P :=
    hmem_succ hp49_P prime_172636312987669081431188969748662793231505794059 (by decide) (by decide) (by decide +kernel)
  have h79_P : 79 ∈ P :=
    hmem_succ hp97_P (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h5_48 : 5 ∣ p_172636312987669081431188969748662793231505794059 + 1 := by decide +kernel
  have h5_79 : 5 ∣ 79 + 1 := by norm_num
  have h5sq : 5 * 5 ∣ (p_172636312987669081431188969748662793231505794059 + 1) * (79 + 1) := mul_dvd_mul h5_48 h5_79
  have hprod : (p_172636312987669081431188969748662793231505794059 + 1) * (79 + 1) ∣ ∏ p ∈ P, (p + 1) :=
    pair_dvd_prod hp48_P h79_P (by decide)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    ((h5sq.trans hprod).trans (dvd_mul_left _ _))

end OMA.Pocklington488

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he => ?_⟩
  intros
  exact False.elim (OMA.Pocklington488.refute_488 h hiff he (by norm_num) (by assumption))
