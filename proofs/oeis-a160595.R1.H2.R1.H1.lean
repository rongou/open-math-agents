import OMAReductions.R_oeis_a160595_R1_H2_R1
import Mathlib

open Finset

namespace OeisA160595H1Proof

private def L49 : List ℕ :=
  [3, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149,
   167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317,
   347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503]

private def A49 : Finset ℕ := L49.toFinset

private def hasSmallDiv (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19].any (fun d => d < n && n % d == 0)

private lemma not_prime_of_hasSmallDiv {p : ℕ} (h : hasSmallDiv p = true) : ¬ p.Prime := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd_mem, hd⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro hp
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd.2
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma L49_nodup : L49.Nodup := by decide
private lemma L49_len : L49.length = 49 := by decide
private lemma L49_prod_bound : 2 * L49.prod ≤ 5 * (L49.map (· - 1)).prod := by decide
private lemma L49_bounds : ∀ q ∈ L49, 2 ≤ q ∧ q ≤ 503 := by decide

private def goodCheck (p : ℕ) : Bool :=
  503 < p || p < 2 || p == 2 || p == 5 || (p != 3 && p % 3 != 2) || hasSmallDiv p || p ∈ L49

private def checkTree : ℕ → ℕ → Bool
  | 0, lo => goodCheck lo
  | d + 1, lo => checkTree d lo && checkTree d (lo + 2 ^ d)

private lemma checkTree_sound (d lo : ℕ) (h : checkTree d lo = true) :
    ∀ p, lo ≤ p → p < lo + 2 ^ d → goodCheck p = true := by
  induction d generalizing lo with
  | zero =>
    intro p h1 h2
    have heq : p = lo := by omega
    subst heq
    exact h
  | succ d ih =>
    intro p h1 h2
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact ih lo h.1 p h1 hlt
    · exact ih (lo + 2 ^ d) h.2 p (by omega) (by rw [pow_succ] at h2; omega)

private lemma checkTree_9 : checkTree 9 0 = true := by decide

private lemma L49_cover_check (p : ℕ) (hp : p ≤ 503) : goodCheck p = true :=
  checkTree_sound 9 0 checkTree_9 p (Nat.zero_le p) (by omega)

private lemma A49_card : A49.card = 49 := by
  unfold A49
  rw [List.toFinset_card_of_nodup L49_nodup, L49_len]

private lemma A49_prod_bound :
    2 * (∏ q ∈ A49, q) ≤ 5 * (∏ q ∈ A49, (q - 1)) := by
  unfold A49
  have h1 : ∏ q ∈ L49.toFinset, q = L49.prod := by
    rw [List.prod_toFinset _ L49_nodup]
    simp
  have h2 : ∏ q ∈ L49.toFinset, (q - 1) = (L49.map (· - 1)).prod := by
    rw [List.prod_toFinset _ L49_nodup]
  rw [h1, h2]
  exact L49_prod_bound

private lemma mem_A49_of_good {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (h3 : p = 3 ∨ p % 3 = 2) (hle : p ≤ 503) : p ∈ A49 := by
  have hchk := L49_cover_check p hle
  unfold goodCheck at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  have hp_ge2 : ¬ p < 2 := by have := hp.two_le; omega
  have h3not : ¬ (p ≠ 3 ∧ p % 3 ≠ 2) := by
    rintro ⟨h1, h2⟩
    rcases h3 with rfl | hmod
    · exact h1 rfl
    · exact h2 hmod
  have hndiv : ¬ hasSmallDiv p = true := fun hd => not_prime_of_hasSmallDiv hd hp
  have hnotgt : ¬ 503 < p := by omega
  have hmemL : p ∈ L49 := by tauto
  exact List.mem_toFinset.mpr hmemL

private lemma cross_mul_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 1 ≤ b := le_trans ha hab
  zify [ha, hb]
  nlinarith

private lemma prod_ratio_le_of_card_le {T A : Finset ℕ}
    (hcard : T.card ≤ A.card)
    (hA2 : ∀ q ∈ A, 2 ≤ q)
    (hdom : ∀ p ∈ T, p ∉ A → ∀ q ∈ A, q ≤ p) :
    (∏ p ∈ T, p) * (∏ q ∈ A, (q - 1)) ≤ (∏ q ∈ A, q) * (∏ p ∈ T, (p - 1)) := by
  classical
  let Tlo := T ∩ A
  let Thi := T \ A
  let R := A \ Tlo
  have hT_disj : Disjoint Tlo Thi := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hT_union : Tlo ∪ Thi = T := by ext x; simp only [Tlo, Thi, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hA_disj : Disjoint Tlo R := Finset.disjoint_sdiff
  have hA_union : Tlo ∪ R = A := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have hThi_le_R : Thi.card ≤ R.card := by
    have h1 : Tlo.card + Thi.card = T.card := by
      rw [← Finset.card_union_of_disjoint hT_disj, hT_union]
    have h2 : Tlo.card + R.card = A.card := by
      rw [← Finset.card_union_of_disjoint hA_disj, hA_union]
    omega
  obtain ⟨R', hR'_sub, hR'_card⟩ := Finset.exists_subset_card_eq hThi_le_R
  let R'' := R \ R'
  have hR_disj : Disjoint R' R'' := Finset.disjoint_sdiff
  have hR_union : R' ∪ R'' = R := Finset.union_sdiff_of_subset hR'_sub
  have heq_card : Fintype.card {x // x ∈ Thi} = Fintype.card {y // y ∈ R'} := by
    simp [hR'_card]
  let e : {x // x ∈ Thi} ≃ {y // y ∈ R'} := Fintype.equivOfCardEq heq_card
  have hpair : ∀ x : {x // x ∈ Thi}, (x : ℕ) * ((e x : ℕ) - 1) ≤ (e x : ℕ) * ((x : ℕ) - 1) := by
    intro x
    have hxT : (x : ℕ) ∈ T := (Finset.mem_sdiff.mp x.2).1
    have hxnotA : (x : ℕ) ∉ A := (Finset.mem_sdiff.mp x.2).2
    have heyA : (e x : ℕ) ∈ A := (Finset.mem_sdiff.mp (hR'_sub (e x).2)).1
    have hle : (e x : ℕ) ≤ (x : ℕ) := hdom x hxT hxnotA (e x) heyA
    exact cross_mul_le (by have := hA2 (e x) heyA; omega) hle
  have hprod_bij :
      (∏ x ∈ Thi, x) * (∏ y ∈ R', (y - 1)) ≤ (∏ y ∈ R', y) * (∏ x ∈ Thi, (x - 1)) := by
    have h1 : ∏ x : {x // x ∈ Thi}, ((x : ℕ) * ((e x : ℕ) - 1)) ≤
        ∏ x : {x // x ∈ Thi}, ((e x : ℕ) * ((x : ℕ) - 1)) :=
      Finset.prod_le_prod' fun x _ => hpair x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h1
    have hL1 : ∏ x : {x // x ∈ Thi}, (x : ℕ) = ∏ x ∈ Thi, x := by
      simpa using Finset.prod_attach Thi (fun x => x)
    have hL2 : ∏ x : {x // x ∈ Thi}, ((e x : ℕ) - 1) = ∏ y ∈ R', (y - 1) := by
      calc ∏ x : {x // x ∈ Thi}, ((e x : ℕ) - 1)
          = ∏ y : {y // y ∈ R'}, ((y : ℕ) - 1) :=
            Fintype.prod_equiv e _ (fun y => (y : ℕ) - 1) (fun _ => rfl)
        _ = ∏ y ∈ R', (y - 1) := by simpa using Finset.prod_attach R' (fun y => y - 1)
    have hR1 : ∏ x : {x // x ∈ Thi}, (e x : ℕ) = ∏ y ∈ R', y := by
      calc ∏ x : {x // x ∈ Thi}, (e x : ℕ)
          = ∏ y : {y // y ∈ R'}, (y : ℕ) :=
            Fintype.prod_equiv e _ (fun y => (y : ℕ)) (fun _ => rfl)
        _ = ∏ y ∈ R', y := by simpa using Finset.prod_attach R' (fun y => y)
    have hR2 : ∏ x : {x // x ∈ Thi}, ((x : ℕ) - 1) = ∏ x ∈ Thi, (x - 1) := by
      simpa using Finset.prod_attach Thi (fun x => x - 1)
    rwa [hL1, hL2, hR1, hR2] at h1
  have hR''_le : ∏ y ∈ R'', (y - 1) ≤ ∏ y ∈ R'', y :=
    Finset.prod_le_prod' fun y _ => Nat.sub_le y 1
  have hT_p : ∏ p ∈ T, p = (∏ p ∈ Tlo, p) * (∏ p ∈ Thi, p) := by
    rw [← hT_union, Finset.prod_union hT_disj]
  have hT_pm1 : ∏ p ∈ T, (p - 1) = (∏ p ∈ Tlo, (p - 1)) * (∏ p ∈ Thi, (p - 1)) := by
    rw [← hT_union, Finset.prod_union hT_disj]
  have hA_p : ∏ q ∈ A, q = (∏ q ∈ Tlo, q) * ((∏ q ∈ R', q) * (∏ q ∈ R'', q)) := by
    rw [← hA_union, Finset.prod_union hA_disj, ← hR_union, Finset.prod_union hR_disj]
  have hA_pm1 : ∏ q ∈ A, (q - 1) = (∏ q ∈ Tlo, (q - 1)) * ((∏ q ∈ R', (q - 1)) * (∏ q ∈ R'', (q - 1))) := by
    rw [← hA_union, Finset.prod_union hA_disj, ← hR_union, Finset.prod_union hR_disj]
  rw [hT_p, hT_pm1, hA_p, hA_pm1]
  have hmul := Nat.mul_le_mul hprod_bij hR''_le
  have hstep := Nat.mul_le_mul_left ((∏ p ∈ Tlo, p) * (∏ p ∈ Tlo, (p - 1))) hmul
  calc
    (∏ p ∈ Tlo, p) * (∏ p ∈ Thi, p) *
        ((∏ q ∈ Tlo, (q - 1)) * ((∏ q ∈ R', (q - 1)) * (∏ q ∈ R'', (q - 1))))
      = (∏ p ∈ Tlo, p) * (∏ p ∈ Tlo, (p - 1)) *
        ((∏ x ∈ Thi, x) * (∏ y ∈ R', (y - 1)) * (∏ y ∈ R'', (y - 1))) := by ring
    _ ≤ (∏ p ∈ Tlo, p) * (∏ p ∈ Tlo, (p - 1)) *
        ((∏ y ∈ R', y) * (∏ x ∈ Thi, (x - 1)) * (∏ y ∈ R'', y)) := hstep
    _ = (∏ q ∈ Tlo, q) * ((∏ q ∈ R', q) * (∏ q ∈ R'', q)) *
        ((∏ p ∈ Tlo, (p - 1)) * (∏ p ∈ Thi, (p - 1))) := by ring

private lemma step_mul_bound {a p : ℕ} (ha : 1 ≤ a) (hap : a ≤ p) :
    (a - 1) * p ≤ a * (p - 1) := by
  have hp : 1 ≤ p := le_trans ha hap
  zify [ha, hp]
  nlinarith

private lemma odd_prime_gt_7 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : 11 ≤ p := by
  by_contra h
  have : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num at hp

private lemma odd_prime_gt_13 {p : ℕ} (hp : p.Prime) (hgt : 13 < p) : 17 ≤ p := by
  by_contra h
  have : p = 14 ∨ p = 15 ∨ p = 16 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num at hp

private lemma odd_prime_gt_19 {p : ℕ} (hp : p.Prime) (hgt : 19 < p) : 23 ≤ p := by
  by_contra h
  have : p = 20 ∨ p = 21 ∨ p = 22 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num at hp

end OeisA160595H1Proof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a160595_R1_H2_R1.H1 := by
  intro n hn1 hodd hsqf hnotp hndvd hdvd2
  have hn0 : n ≠ 0 := by omega
  set S := n.primeFactors
  have hprod_S : ∏ p ∈ S, p = n := Nat.prod_primeFactors_of_squarefree hsqf
  have htot_S : n.totient = ∏ p ∈ S, (p - 1) := by
    have hmul := Nat.totient_mul_prod_primeFactors n
    change n.totient * (∏ p ∈ S, p) = n * (∏ p ∈ S, (p - 1)) at hmul
    rw [hprod_S] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by linarith)
  have hS_odd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    intro h2
    subst h2
    have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
  obtain ⟨c, hc_eq⟩ := hdvd2
  -- hc_eq : 2 * (n - 1) = n.totient * c
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hc_odd : Odd c := by
    rw [Nat.odd_iff]
    by_contra h
    have h2c : 2 ∣ c := by omega
    obtain ⟨k, rfl⟩ := h2c
    have hdiv : n.totient ∣ n - 1 := ⟨k, by linarith⟩
    exact hndvd hdiv
  have hc_ge3 : 3 ≤ c := by
    have htot_le : n.totient ≤ n - 1 := by
      have := Nat.totient_le n
      have hne : n.totient ≠ n := by
        intro heq
        have hlt := Nat.totient_lt n hn1
        omega
      omega
    have hc_ne0 : c ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc_eq; omega
    have hc_ne1 : c ≠ 1 := by
      intro h1; rw [h1, mul_one] at hc_eq; omega
    have := hc_odd
    obtain ⟨k, rfl⟩ := hc_odd
    omega
  have hc_lt_2n : c * n.totient < 2 * n := by
    have : c * n.totient = 2 * (n - 1) := by linarith
    omega
  have hnot_dvd_c : ∀ q ∈ S, ¬ q ∣ c := by
    intro q hq hqc
    have hqpr := (hS_odd q hq).1
    have hq2 := (hS_odd q hq).2
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hq2n1 : q ∣ 2 * (n - 1) := by
      rw [hc_eq]
      exact dvd_mul_of_dvd_right hqc n.totient
    have hcop : Nat.Coprime q 2 := hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := hqpr.two_le; have := Nat.le_of_dvd (by decide) h; omega)
    have hqn1 : q ∣ n - 1 := hcop.dvd_of_dvd_mul_left hq2n1
    have hq1 : q ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hqn hqn1
    exact hqpr.not_dvd_one hq1
  have hnot_dvd_pm1 : ∀ q ∈ S, ∀ p ∈ S, ¬ q ∣ p - 1 := by
    intro q hq p hp hqpm1
    have hqpr := (hS_odd q hq).1
    have hq2 := (hS_odd q hq).2
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hpm1_tot : p - 1 ∣ n.totient := by
      rw [htot_S]
      exact Finset.dvd_prod_of_mem _ hp
    have hq2n1 : q ∣ 2 * (n - 1) := by
      rw [hc_eq]
      exact dvd_mul_of_dvd_left (dvd_trans hqpm1 hpm1_tot) c
    have hcop : Nat.Coprime q 2 := hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := hqpr.two_le; have := Nat.le_of_dvd (by decide) h; omega)
    have hqn1 : q ∣ n - 1 := hcop.dvd_of_dvd_mul_left hq2n1
    have hq1 : q ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hqn hqn1
    exact hqpr.not_dvd_one hq1
  -- Prove Part 2 first: 3 ∣ n → 50 ≤ (S.erase 5).card
  have hpart2 : 3 ∣ n → 50 ≤ (S.erase 5).card := by
    intro h3dvd
    have h3S : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨by norm_num, h3dvd, hn0⟩
    have h3nc : ¬ 3 ∣ c := hnot_dvd_c 3 h3S
    set T := S.erase 5
    have hT_ineq : 5 * (∏ p ∈ T, (p - 1)) < 2 * (∏ p ∈ T, p) := by
      by_cases h5 : 5 ∈ S
      · have h5nc : ¬ 5 ∣ c := hnot_dvd_c 5 h5
        have hc7 : 7 ≤ c := by
          by_contra hlt
          have hc2 : c % 2 = 1 := Nat.odd_iff.mp hc_odd
          have h35 : c = 3 ∨ c = 5 := by omega
          rcases h35 with rfl | rfl
          · exact h3nc (dvd_refl 3)
          · exact h5nc (dvd_refl 5)
        have hn5 : n = 5 * (∏ p ∈ T, p) := by
          rw [← hprod_S, ← Finset.mul_prod_erase S _ h5]
        have htot5 : n.totient = 4 * (∏ p ∈ T, (p - 1)) := by
          rw [htot_S, ← Finset.mul_prod_erase S _ h5]
        have h28 : 28 * (∏ p ∈ T, (p - 1)) < 10 * (∏ p ∈ T, p) := by
          calc 28 * (∏ p ∈ T, (p - 1))
              = 7 * (4 * (∏ p ∈ T, (p - 1))) := by ring
            _ ≤ c * n.totient := by rw [htot5]; exact Nat.mul_le_mul_right _ hc7
            _ < 2 * n := hc_lt_2n
            _ = 10 * (∏ p ∈ T, p) := by rw [hn5]; ring
        omega
      · have hTeq : T = S := Finset.erase_eq_of_notMem h5
        have hc5 : 5 ≤ c := by
          have hc2 : c % 2 = 1 := Nat.odd_iff.mp hc_odd
          have h3m : c % 3 ≠ 0 := fun h => h3nc (Nat.dvd_of_mod_eq_zero h)
          omega
        rw [hTeq, ← htot_S, hprod_S]
        calc 5 * n.totient ≤ c * n.totient := Nat.mul_le_mul_right _ hc5
          _ < 2 * n := hc_lt_2n
    by_contra hlt50
    have hT_card : T.card ≤ OeisA160595H1Proof.A49.card := by
      rw [OeisA160595H1Proof.A49_card]
      omega
    have hA2 : ∀ q ∈ OeisA160595H1Proof.A49, 2 ≤ q := fun q hq =>
      (OeisA160595H1Proof.L49_bounds q (List.mem_toFinset.mp hq)).1
    have hdom : ∀ p ∈ T, p ∉ OeisA160595H1Proof.A49 → ∀ q ∈ OeisA160595H1Proof.A49, q ≤ p := by
      intro p hpT hpnotA q hqA
      have hq503 : q ≤ 503 := (OeisA160595H1Proof.L49_bounds q (List.mem_toFinset.mp hqA)).2
      have hpS : p ∈ S := Finset.mem_of_mem_erase hpT
      have hp5 : p ≠ 5 := Finset.ne_of_mem_erase hpT
      have hppr := (hS_odd p hpS).1
      have hp2 := (hS_odd p hpS).2
      have hp_mod3 : p = 3 ∨ p % 3 = 2 := by
        by_cases hp3 : p = 3
        · exact Or.inl hp3
        · right
          have h3np : ¬ 3 ∣ p := fun h => hp3 ((hppr.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
          have h3npm1 : ¬ 3 ∣ p - 1 := hnot_dvd_pm1 3 h3S p hpS
          have hmod0 : p % 3 ≠ 0 := fun h => h3np (Nat.dvd_of_mod_eq_zero h)
          have hmod1 : p % 3 ≠ 1 := fun h => h3npm1 (Nat.dvd_of_mod_eq_zero (by omega))
          omega
      have hp_gt503 : 503 < p := by
        by_contra hle
        exact hpnotA (OeisA160595H1Proof.mem_A49_of_good hppr hp2 hp5 hp_mod3 (by omega))
      omega
    have hratio := OeisA160595H1Proof.prod_ratio_le_of_card_le hT_card hA2 hdom
    have hA49_pos : 0 < ∏ q ∈ OeisA160595H1Proof.A49, (q - 1) :=
      Finset.prod_pos fun q hq => by have := hA2 q hq; omega
    have hbound : 2 * (∏ p ∈ T, p) * (∏ q ∈ OeisA160595H1Proof.A49, (q - 1)) ≤
        5 * (∏ p ∈ T, (p - 1)) * (∏ q ∈ OeisA160595H1Proof.A49, (q - 1)) := by
      calc 2 * (∏ p ∈ T, p) * (∏ q ∈ OeisA160595H1Proof.A49, (q - 1))
          = 2 * ((∏ p ∈ T, p) * (∏ q ∈ OeisA160595H1Proof.A49, (q - 1))) := by ring
        _ ≤ 2 * ((∏ q ∈ OeisA160595H1Proof.A49, q) * (∏ p ∈ T, (p - 1))) :=
            Nat.mul_le_mul_left 2 hratio
        _ = (2 * (∏ q ∈ OeisA160595H1Proof.A49, q)) * (∏ p ∈ T, (p - 1)) := by ring
        _ ≤ (5 * (∏ q ∈ OeisA160595H1Proof.A49, (q - 1))) * (∏ p ∈ T, (p - 1)) :=
            Nat.mul_le_mul_right _ OeisA160595H1Proof.A49_prod_bound
        _ = 5 * (∏ p ∈ T, (p - 1)) * (∏ q ∈ OeisA160595H1Proof.A49, (q - 1)) := by ring
    have hle_final : 2 * (∏ p ∈ T, p) ≤ 5 * (∏ p ∈ T, (p - 1)) :=
      Nat.le_of_mul_le_mul_right hbound hA49_pos
    omega
  refine ⟨?_, hpart2⟩
  -- Part 1: 5 ≤ S.card
  by_contra hlt5
  have hS_le4 : S.card ≤ 4 := by omega
  have h3ndvd : ¬ 3 ∣ n := by
    intro h3
    have h50 := hpart2 h3
    have hle : (S.erase 5).card ≤ S.card := Finset.card_erase_le
    omega
  have hS_ge5 : ∀ p ∈ S, 5 ≤ p := by
    intro p hp
    have hpr := (hS_odd p hp).1
    have hp2 := (hS_odd p hp).2
    have hp3 : p ≠ 3 := fun h => h3ndvd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have := hpr.two_le
    have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
    omega
  -- Prove c = 3 via (5/4)^4 = 625/256 < 5/2
  have hc_eq3 : c = 3 := by
    have hpow : 4 ^ S.card * n ≤ 5 ^ S.card * n.totient := by
      rw [htot_S, ← hprod_S]
      have h1 : ∏ p ∈ S, (4 * p) ≤ ∏ p ∈ S, (5 * (p - 1)) :=
        Finset.prod_le_prod' fun p hp =>
          OeisA160595H1Proof.step_mul_bound (by decide) (hS_ge5 p hp)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
      exact h1
    have h54 : 5 ^ S.card * 4 ^ 4 ≤ 5 ^ 4 * 4 ^ S.card := by
      have hle4 : S.card ≤ 4 := hS_le4
      interval_cases S.card <;> decide
    have h2n_lt_5tot : 2 * n < 5 * n.totient := by
      have h4pos : 0 < 4 ^ S.card := by positivity
      have hmul1 : 4 ^ S.card * (2 * 256 * n) ≤ 4 ^ S.card * (2 * 625 * n.totient) := by
        calc 4 ^ S.card * (2 * 256 * n)
            = 2 * 4 ^ 4 * (4 ^ S.card * n) := by ring
          _ ≤ 2 * 4 ^ 4 * (5 ^ S.card * n.totient) := Nat.mul_le_mul_left _ hpow
          _ = 2 * (5 ^ S.card * 4 ^ 4) * n.totient := by ring
          _ ≤ 2 * (5 ^ 4 * 4 ^ S.card) * n.totient :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h54)
          _ = 4 ^ S.card * (2 * 625 * n.totient) := by ring
      have h256 : 2 * 256 * n ≤ 2 * 625 * n.totient :=
        Nat.le_of_mul_le_mul_left hmul1 h4pos
      omega
    have hclt5 : c * n.totient < 5 * n.totient := lt_trans hc_lt_2n h2n_lt_5tot
    have hc_lt5 : c < 5 := Nat.lt_of_mul_lt_mul_right hclt5
    obtain ⟨k, rfl⟩ := hc_odd
    omega
  have heq3 : 3 * n.totient = 2 * (n - 1) := by rw [hc_eq3] at hc_eq; linarith
  have hineq3 : 3 * n.totient < 2 * n := by omega
  -- Sort S into an increasing list L
  let L := S.sort (· ≤ ·)
  have hL_nodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_ (hL_sorted.and hL_nodup)
    intro a b _ _ ⟨hle, hne⟩
    exact lt_of_le_of_ne hle hne
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ S := fun p => Finset.mem_sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort (· ≤ ·)
  have hL_toFinset : L.toFinset = S := by
    ext p; simp [hL_mem]
  have hL_prod : L.prod = n := by
    rw [← hprod_S, ← hL_toFinset, List.prod_toFinset _ hL_nodup]
    simp
  have hL_tot : (L.map (· - 1)).prod = n.totient := by
    rw [htot_S, ← hL_toFinset, List.prod_toFinset _ hL_nodup]
  match hL : L with
  | [] =>
    simp at hL_prod
    omega
  | [p₁] =>
    simp at hL_prod
    have hp1S : p₁ ∈ S := (hL_mem p₁).mp (by simp)
    have hp1 : p₁.Prime := (hS_odd p₁ hp1S).1
    rw [← hL_prod] at hnotp
    exact hnotp hp1
  | [p₁, p₂] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hL_prod hL_tot
    have hlt12 : p₁ < p₂ := by simpa using hL_lt
    have hp1S : p₁ ∈ S := (hL_mem p₁).mp (by simp)
    have hp2S : p₂ ∈ S := (hL_mem p₂).mp (by simp)
    have hp1_5 : 5 ≤ p₁ := hS_ge5 p₁ hp1S
    have hp2_7 : 7 ≤ p₂ := by
      have hpr := (hS_odd p₂ hp2S).1
      have hne6 : p₂ ≠ 6 := fun h => by subst h; norm_num at hpr
      omega
    have b1 : 4 * p₁ ≤ 5 * (p₁ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp1_5
    have b2 : 6 * p₂ ≤ 7 * (p₂ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp2_7
    have hmul : (4 * p₁) * (6 * p₂) ≤ (5 * (p₁ - 1)) * (7 * (p₂ - 1)) := Nat.mul_le_mul b1 b2
    have h24 : 24 * n ≤ 35 * n.totient := by
      rw [← hL_tot, ← hL_prod]; linarith
    omega
  | [p₁, p₂, p₃] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hL_prod hL_tot
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hL_lt
    obtain ⟨⟨hlt12, hlt13⟩, hlt23, -⟩ := hL_lt
    have hp1S : p₁ ∈ S := (hL_mem p₁).mp (by simp)
    have hp2S : p₂ ∈ S := (hL_mem p₂).mp (by simp)
    have hp3S : p₃ ∈ S := (hL_mem p₃).mp (by simp)
    have hp1_pr := (hS_odd p₁ hp1S).1
    have hp2_pr := (hS_odd p₂ hp2S).1
    have hp3_pr := (hS_odd p₃ hp3S).1
    have hp1_5 : 5 ≤ p₁ := hS_ge5 p₁ hp1S
    have hp1_eq5 : p₁ = 5 := by
      by_contra hne5
      have hp1_7 : 7 ≤ p₁ := by
        have hne6 : p₁ ≠ 6 := fun h => by subst h; norm_num at hp1_pr
        omega
      have hp2_9 : 9 ≤ p₂ := by
        have hne8 : p₂ ≠ 8 := fun h => by subst h; norm_num at hp2_pr
        omega
      have hp3_11 : 11 ≤ p₃ := by
        have hne10 : p₃ ≠ 10 := fun h => by subst h; norm_num at hp3_pr
        omega
      have b1 : 6 * p₁ ≤ 7 * (p₁ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp1_7
      have b2 : 8 * p₂ ≤ 9 * (p₂ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp2_9
      have b3 : 10 * p₃ ≤ 11 * (p₃ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp3_11
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul b1 b2) b3
      have h480 : 480 * n ≤ 693 * n.totient := by
        rw [← hL_tot, ← hL_prod]; linarith
      omega
    subst hp1_eq5
    have hp2_eq7 : p₂ = 7 := by
      by_contra hne7
      have hp2_11 : 11 ≤ p₂ := by
        have : p₂ ≠ 6 ∧ p₂ ≠ 8 ∧ p₂ ≠ 9 ∧ p₂ ≠ 10 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; norm_num at hp2_pr)
        omega
      have hp3_13 : 13 ≤ p₃ := by
        have hne12 : p₃ ≠ 12 := fun h => by subst h; norm_num at hp3_pr
        omega
      have b2 : 10 * p₂ ≤ 11 * (p₂ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp2_11
      have b3 : 12 * p₃ ≤ 13 * (p₃ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp3_13
      have hmul := Nat.mul_le_mul b2 b3
      have h480 : 480 * n ≤ 715 * n.totient := by
        rw [← hL_tot, ← hL_prod]
        have : 4 * (10 * p₂ * (12 * p₃)) ≤ 4 * (11 * (p₂ - 1) * (13 * (p₃ - 1))) :=
          Nat.mul_le_mul_left 4 hmul
        linarith
      omega
    subst hp2_eq7
    have hp3_35 : p₃ = 35 := by
      rw [← hL_tot, ← hL_prod] at heq3
      omega
    subst hp3_35
    norm_num at hp3_pr
  | [p₁, p₂, p₃, p₄] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hL_prod hL_tot
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hL_lt
    obtain ⟨⟨hlt12, hlt13, hlt14⟩, ⟨hlt23, hlt24⟩, hlt34, -⟩ := hL_lt
    have hp1S : p₁ ∈ S := (hL_mem p₁).mp (by simp)
    have hp2S : p₂ ∈ S := (hL_mem p₂).mp (by simp)
    have hp3S : p₃ ∈ S := (hL_mem p₃).mp (by simp)
    have hp4S : p₄ ∈ S := (hL_mem p₄).mp (by simp)
    have hp1_pr := (hS_odd p₁ hp1S).1
    have hp2_pr := (hS_odd p₂ hp2S).1
    have hp3_pr := (hS_odd p₃ hp3S).1
    have hp4_pr := (hS_odd p₄ hp4S).1
    have hp1_5 : 5 ≤ p₁ := hS_ge5 p₁ hp1S
    have hp1_eq5 : p₁ = 5 := by
      by_contra hne5
      have hp1_7 : 7 ≤ p₁ := by
        have hne6 : p₁ ≠ 6 := fun h => by subst h; norm_num at hp1_pr
        omega
      have hp2_11 : 11 ≤ p₂ := OeisA160595H1Proof.odd_prime_gt_7 hp2_pr (by omega)
      have hp3_13 : 13 ≤ p₃ := by
        have hne12 : p₃ ≠ 12 := fun h => by subst h; norm_num at hp3_pr
        omega
      have hp4_17 : 17 ≤ p₄ := OeisA160595H1Proof.odd_prime_gt_13 hp4_pr (by omega)
      have b1 : 6 * p₁ ≤ 7 * (p₁ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp1_7
      have b2 : 10 * p₂ ≤ 11 * (p₂ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp2_11
      have b3 : 12 * p₃ ≤ 13 * (p₃ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp3_13
      have b4 : 16 * p₄ ≤ 17 * (p₄ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp4_17
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul b1 b2) (Nat.mul_le_mul b3 b4)
      have h11520 : 11520 * n ≤ 17017 * n.totient := by
        rw [← hL_tot, ← hL_prod]; linarith
      omega
    subst hp1_eq5
    have hp2_ne11 : p₂ ≠ 11 := by
      intro h11
      have hnd := hnot_dvd_pm1 5 hp1S p₂ hp2S
      rw [h11] at hnd
      exact hnd (by decide)
    have hp2_cases : p₂ = 7 ∨ p₂ = 13 := by
      by_contra hnot
      have hp2_17 : 17 ≤ p₂ := by
        by_contra hlt17
        have : p₂ = 6 ∨ p₂ = 8 ∨ p₂ = 9 ∨ p₂ = 10 ∨ p₂ = 12 ∨ p₂ = 14 ∨ p₂ = 15 ∨ p₂ = 16 := by
          omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp2_pr
      have hp3_19 : 19 ≤ p₃ := by
        have hne18 : p₃ ≠ 18 := fun h => by subst h; norm_num at hp3_pr
        omega
      have hp4_23 : 23 ≤ p₄ := OeisA160595H1Proof.odd_prime_gt_19 hp4_pr (by omega)
      have b2 : 16 * p₂ ≤ 17 * (p₂ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp2_17
      have b3 : 18 * p₃ ≤ 19 * (p₃ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp3_19
      have b4 : 22 * p₄ ≤ 23 * (p₄ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp4_23
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul b2 b3) b4
      have h25344 : 25344 * n ≤ 37145 * n.totient := by
        rw [← hL_tot, ← hL_prod]
        have : 4 * (16 * p₂ * (18 * p₃) * (22 * p₄)) ≤
            4 * (17 * (p₂ - 1) * (19 * (p₃ - 1)) * (23 * (p₄ - 1))) :=
          Nat.mul_le_mul_left 4 hmul
        linarith
      omega
    rcases hp2_cases with rfl | rfl
    · -- Subcase p₂ = 7: 36 * (p₃ - 1) * (p₄ - 1) = 35 * p₃ * p₄ - 1
      rw [← hL_tot, ← hL_prod] at heq3
      have hpos35 : 1 ≤ 5 * (7 * (p₃ * p₄)) := by nlinarith
      have h36 : 36 * ((p₃ - 1) * (p₄ - 1)) + 1 = 35 * (p₃ * p₄) := by
        have h2 : 2 * (36 * ((p₃ - 1) * (p₄ - 1)) + 1) = 2 * (35 * (p₃ * p₄)) := by
          have : 3 * ((5 - 1) * ((7 - 1) * ((p₃ - 1) * (p₄ - 1)))) = 72 * ((p₃ - 1) * (p₄ - 1)) := by ring
          omega
        omega
      have hp3_1 : 1 ≤ p₃ := by omega
      have hp4_1 : 1 ≤ p₄ := by omega
      have hz : (36 : ℤ) * ((p₃ : ℤ) - 1) * ((p₄ : ℤ) - 1) + 1 = 35 * (p₃ : ℤ) * (p₄ : ℤ) := by
        have h36z : ((36 * ((p₃ - 1) * (p₄ - 1)) + 1 : ℕ) : ℤ) = ((35 * (p₃ * p₄) : ℕ) : ℤ) :=
          congrArg Nat.cast h36
        push_cast [Nat.cast_sub hp3_1, Nat.cast_sub hp4_1] at h36z
        linarith
      have hp3_ge37 : 37 ≤ p₃ := by
        by_contra hle36
        have hlt_z : (p₃ : ℤ) < (p₄ : ℤ) := by exact_mod_cast hlt34
        have h3_ge8 : (8 : ℤ) ≤ (p₃ : ℤ) := by exact_mod_cast (show 8 ≤ p₃ by omega)
        have h3_le36 : (p₃ : ℤ) ≤ 36 := by exact_mod_cast (show p₃ ≤ 36 by omega)
        nlinarith
      have h1259 : (p₃ - 36) * (p₄ - 36) = 1259 := by
        have hp3_36 : 36 ≤ p₃ := by omega
        have hp4_36 : 36 ≤ p₄ := by omega
        have hz2 : ((p₃ : ℤ) - 36) * ((p₄ : ℤ) - 36) = 1259 := by linarith
        have hz3 : (((p₃ - 36) * (p₄ - 36) : ℕ) : ℤ) = (1259 : ℤ) := by
          push_cast [Nat.cast_sub hp3_36, Nat.cast_sub hp4_36]
          exact hz2
        exact_mod_cast hz3
      have hpr1259 : Nat.Prime 1259 := by norm_num
      have hdvd1259 : (p₃ - 36) ∣ 1259 := ⟨p₄ - 36, h1259.symm⟩
      rcases hpr1259.eq_one_or_self_of_dvd (p₃ - 36) hdvd1259 with h1 | hself
      · have hp4_1295 : p₄ = 1295 := by rw [h1, one_mul] at h1259; omega
        subst hp4_1295
        norm_num at hp4_pr
      · rw [hself] at h1259
        have hp4_37 : p₄ - 36 = 1 := by omega
        omega
    · -- Subcase p₂ = 13: forces p₃ = 17
      have hp3_eq17 : p₃ = 17 := by
        by_contra hne17
        have hp3_19 : 19 ≤ p₃ := by
          have : p₃ ≠ 14 ∧ p₃ ≠ 15 ∧ p₃ ≠ 16 ∧ p₃ ≠ 18 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; norm_num at hp3_pr)
          omega
        have hp4_23 : 23 ≤ p₄ := OeisA160595H1Proof.odd_prime_gt_19 hp4_pr (by omega)
        have b3 : 18 * p₃ ≤ 19 * (p₃ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp3_19
        have b4 : 22 * p₄ ≤ 23 * (p₄ - 1) := OeisA160595H1Proof.step_mul_bound (by decide) hp4_23
        have hmul := Nat.mul_le_mul b3 b4
        have h19008 : 19008 * n ≤ 28405 * n.totient := by
          rw [← hL_tot, ← hL_prod]
          have : 48 * (18 * p₃ * (22 * p₄)) ≤ 48 * (19 * (p₃ - 1) * (23 * (p₄ - 1))) :=
            Nat.mul_le_mul_left 48 hmul
          linarith
        omega
      subst hp3_eq17
      rw [← hL_tot, ← hL_prod] at heq3
      omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL_len
    omega
