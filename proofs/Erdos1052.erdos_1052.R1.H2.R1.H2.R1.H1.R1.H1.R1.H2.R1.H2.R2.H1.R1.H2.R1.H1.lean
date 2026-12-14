import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

private def powMod (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := powMod a (e / 2) m
    let sq := (h * h) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m

private lemma powMod_cast (a e m : ℕ) : ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split_ifs with h0 heven
    · simp [h0]
    · have hih := ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      have he : e / 2 + e / 2 = e := by omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [hih, ← pow_add, he]
    · have hih := ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      have he : e / 2 + e / 2 + 1 = e := by omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add, ← pow_succ, he]

private lemma list_prod_dvd_of_coprime {l : List ℕ} {m : ℕ}
    (hc : l.Pairwise Nat.Coprime) (hd : ∀ x ∈ l, x ∣ m) : l.prod ∣ m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    have ha : a ∣ m := hd a (by simp)
    have ht : t.prod ∣ m := ih hc.2 (fun x hx => hd x (by simp [hx]))
    have hcop : Nat.Coprime a t.prod := Nat.coprime_list_prod_right_iff.mpr hc.1
    exact hcop.mul_dvd_of_dvd_of_dvd ha ht

private lemma prime_pow_dvd_of_not_dvd_div {r k m N : ℕ} (hr : r.Prime) (_hk : 0 < k)
    (hN : N ≠ 0) (hrN : r ^ k ∣ N) (hmN : m ∣ N) (hnd : ¬ m ∣ N / r) : r ^ k ∣ m := by
  by_contra! hnot
  have hm0 : m ≠ 0 := by rintro rfl; exact hN (Nat.zero_dvd.mp hmN)
  have h1 : padicValNat r m < k := by
    have : Fact r.Prime := ⟨hr⟩
    by_contra! hge
    exact hnot ((padicValNat_dvd_iff_le hm0).mpr hge)
  have hrm : r * m ∣ N := by
    have : Fact r.Prime := ⟨hr⟩
    let j := padicValNat r m
    let t := ordCompl[r] m
    have hmt : r ^ j * t = m := by
      change r ^ padicValNat r m * ordCompl[r] m = m
      rw [← Nat.factorization_def m hr]
      exact Nat.ordProj_mul_ordCompl_eq_self m r
    have hj_lt : j + 1 ≤ k := h1
    have hcop : Nat.Coprime (r ^ k) t :=
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hr hm0)).pow_left k
    have htN : t ∣ N := (Nat.ordCompl_dvd m r).trans hmN
    have hpowN : r ^ k * t ∣ N := hcop.mul_dvd_of_dvd_of_dvd hrN htN
    have hrj : r * (r ^ j * t) ∣ r ^ k * t := by
      have : r * (r ^ j * t) = r ^ (j + 1) * t := by rw [pow_succ']; ring
      rw [this]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow r hj_lt) t
    rw [hmt] at hrj
    exact hrj.trans hpowN
  exact hnd (Nat.dvd_div_of_mul_dvd hrm)

private lemma pocklington_prime {p F R a : ℕ} (fs : List (ℕ × ℕ))
    (hp1 : 1 < p) (hFR : p - 1 = F * R) (hFsq : p < F * F)
    (hFprod : (fs.map (fun x => x.1 ^ x.2)).prod = F)
    (hFcop : (fs.map (fun x => x.1 ^ x.2)).Pairwise Nat.Coprime)
    (hFpr : ∀ x ∈ fs, x.1.Prime ∧ 0 < x.2 ∧ x.1 ^ x.2 ∣ F)
    (hpow1 : powMod a (p - 1) p = 1)
    (hcheck : ∀ x ∈ fs, 0 < powMod a ((p - 1) / x.1) p ∧
      Nat.gcd (powMod a ((p - 1) / x.1) p - 1) p = 1) : p.Prime := by
  by_contra hnot
  let d := p.minFac
  have hd : d.Prime := Nat.minFac_prime hp1.ne'
  have hdp : d ∣ p := Nat.minFac_dvd p
  have hdsq : d * d ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self hp1.le hnot
  have : Fact d.Prime := ⟨hd⟩
  have hpow_d : (a : ZMod d) ^ (p - 1) = 1 := by
    have hc := powMod_cast a (p - 1) p
    rw [hpow1] at hc
    have h0 := congrArg (ZMod.castHom hdp (ZMod d)) hc
    simpa only [map_pow, map_natCast, map_one, Nat.cast_one] using h0.symm
  have ha0 : (a : ZMod d) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow_d
    exact one_ne_zero hpow_d.symm
  have hord_dvd : orderOf (a : ZMod d) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow_d
  have hF_dvd_ord : F ∣ orderOf (a : ZMod d) := by
    rw [← hFprod]
    apply list_prod_dvd_of_coprime hFcop
    intro y hy
    obtain ⟨⟨r, k⟩, hmem, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hr, hk, hrF⟩ := hFpr (r, k) hmem
    obtain ⟨hpos, hgcd⟩ := hcheck (r, k) hmem
    have hnd : ¬ orderOf (a : ZMod d) ∣ (p - 1) / r := by
      intro hdvd
      have hone : (a : ZMod d) ^ ((p - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hc := powMod_cast a ((p - 1) / r) p
      have h0 := congrArg (ZMod.castHom hdp (ZMod d)) hc
      have hmod1 : ((powMod a ((p - 1) / r) p : ℕ) : ZMod d) = 1 := by
        rw [map_natCast, map_pow, map_natCast, hone] at h0
        exact h0
      have hd_sub : d ∣ powMod a ((p - 1) / r) p - 1 := by
        have h1 : ((powMod a ((p - 1) / r) p - 1 : ℕ) : ZMod d) = 0 := by
          rw [Nat.cast_sub hpos, hmod1, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      have hd1 : d ∣ 1 := hgcd ▸ Nat.dvd_gcd hd_sub hdp
      exact hd.not_dvd_one hd1
    exact prime_pow_dvd_of_not_dvd_div hr hk (by omega)
      (hrF.trans (hFR ▸ dvd_mul_right F R)) hord_dvd hnd
  have hord_d1 : orderOf (a : ZMod d) ∣ d - 1 := ZMod.orderOf_dvd_card_sub_one ha0
  have hF_le : F ≤ d - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.one_lt) (hF_dvd_ord.trans hord_d1)
  have hd1 := hd.one_lt
  have hlt : F < d := by omega
  have hFF : F * F < d * d := by nlinarith
  omega

private lemma dvd_fermat_of_powMod {k p : ℕ} (hp : 1 < p)
    (h : powMod 65537 (2 ^ k) p = p - 1) : p ∣ 65537 ^ (2 ^ k) + 1 := by
  have hc := powMod_cast 65537 (2 ^ k) p
  rw [h] at hc
  have h1 : (65537 : ZMod p) ^ (2 ^ k) = ((p - 1 : ℕ) : ZMod p) := hc.symm
  rw [Nat.cast_sub hp.le, ZMod.natCast_self, Nat.cast_one, zero_sub] at h1
  have hz : ((65537 ^ (2 ^ k) + 1 : ℕ) : ZMod p) = 0 := by
    calc
      ((65537 ^ (2 ^ k) + 1 : ℕ) : ZMod p) = (65537 : ZMod p) ^ (2 ^ k) + 1 := by push_cast; rfl
      _ = -1 + 1 := by rw [h1]
      _ = 0 := neg_add_cancel 1
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private lemma elim_depth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    {k p q : ℕ} (hstep : ∀ x ∈ S, x ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ x - 1)
    (hcomp : 65537 ^ (2 ^ k) + 1 ∣ 2 * n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpdvd : p ∣ 65537 ^ (2 ^ k) + 1)
    (hpnot : ¬ 2 ^ (k + 16) ∣ p - 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 5057) (hqdvd : q ∣ 1 + p)
    (hqforb : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 3967) :
    False := by
  have hpn : p ∣ n := (hp.coprime_iff_not_dvd.mpr (fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).dvd_of_dvd_mul_left
    (hpdvd.trans hcomp)
  have hpsq : ¬ p ^ 2 ∣ n := by
    intro hsq
    exact hpnot (hstep p ((hS p).mpr ⟨hp, hp2, hsq⟩) hpdvd)
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac1 : n.factorization p = 1 := by
    have hpos : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
    have hlt : n.factorization p < 2 := by
      by_contra! hge
      exact hpsq ((hp.pow_dvd_iff_le_factorization hn0).mpr hge)
    omega
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have h1p : 1 + p ∣ 2 * n := by
    rw [← hprod]
    have hd := Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hp_mem
    simpa [hfac1] using hd
  have hqn : q ∣ n := (hq.coprime_iff_not_dvd.mpr (fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).dvd_of_dvd_mul_left
    (hqdvd.trans h1p)
  rcases hsmall q hq hqn hqlt with h | h | h | h | h | h | h | h | h <;>
    exact absurd h (by simp [hqforb])

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hn S hS hsmall h65537 he16 he64 he128 k hstep
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp65537 : Nat.Prime 65537 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.Erdos1052H2H2R2.prime_65537
  have h65537_sq : 65537 ^ 2 ∣ n := ((hS 65537).mp h65537).2.2
  have h65537_dvd : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h65537_sq
  have he0 : n.factorization 65537 ≠ 0 := (hp65537.factorization_pos_of_dvd hn0 h65537_dvd).ne'
  have hk4 : 4 ≤ k := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le he0).mp (by simpa [pow_two] using he16)
  have hm_decomp : 2 ^ k * ordCompl[2] (n.factorization 65537) = n.factorization 65537 := by
    change 2 ^ padicValNat 2 (n.factorization 65537) * ordCompl[2] (n.factorization 65537) =
      n.factorization 65537
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.ordProj_mul_ordCompl_eq_self _ 2
  have hm_odd : ∃ t : ℕ, ordCompl[2] (n.factorization 65537) = 2 * t + 1 := by
    rcases Nat.even_or_odd (ordCompl[2] (n.factorization 65537)) with he | ⟨t, ht⟩
    · exact False.elim (Nat.not_dvd_ordCompl Nat.prime_two he0 he.two_dvd)
    · exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hm_odd
  rw [ht] at hm_decomp
  have hk5 : k ≠ 5 := by
    intro hk5
    rw [hk5] at hm_decomp
    omega
  have hk6 : k ≠ 6 := by
    intro hk6
    rw [hk6] at hm_decomp
    omega
  have hcomp : 65537 ^ (2 ^ k) + 1 ∣ 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.fermat_component
      hn0 hp65537 h65537_sq (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  by_contra! hklt
  have hcases : k = 4 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hcases with hk | hk | hk | hk
  · have hstep' : ∀ x ∈ S, x ∣ 65537 ^ (2 ^ 4) + 1 → 2 ^ (4 + 16) ∣ x - 1 := by simpa [hk] using hstep
    have hcomp' : 65537 ^ (2 ^ 4) + 1 ∣ 2 * n := by simpa [hk] using hcomp
    have hp : Nat.Prime 4365089 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.pocklington_prime
        (p := 4365089) (F := 2912) (R := 1499) (a := 12) [(2, 5), (7, 1), (13, 1)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide +kernel)
    have hpdvd : 4365089 ∣ 65537 ^ (2 ^ 4) + 1 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.dvd_fermat_of_powMod
        (by decide) (by decide +kernel)
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.elim_depth
      hn hS hsmall hstep' hcomp' hp (by decide) hpdvd (by decide)
      (by decide : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide)
  · have hstep' : ∀ x ∈ S, x ∣ 65537 ^ (2 ^ 7) + 1 → 2 ^ (7 + 16) ∣ x - 1 := by simpa [hk] using hstep
    have hcomp' : 65537 ^ (2 ^ 7) + 1 ∣ 2 * n := by simpa [hk] using hcomp
    have hp : Nat.Prime 14379237889 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.pocklington_prime
        (p := 14379237889) (F := 6747648) (R := 2131) (a := 29) [(2, 9), (3, 1), (23, 1), (191, 1)]
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hpdvd : 14379237889 ∣ 65537 ^ (2 ^ 7) + 1 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.dvd_fermat_of_powMod
        (by decide) (by decide +kernel)
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.elim_depth
      hn hS hsmall hstep' hcomp' hp (by decide) hpdvd (by norm_num)
      (by decide +kernel : Nat.Prime 83) (by decide) (by decide) (by norm_num) (by decide)
  · have hstep' : ∀ x ∈ S, x ∣ 65537 ^ (2 ^ 8) + 1 → 2 ^ (8 + 16) ∣ x - 1 := by simpa [hk] using hstep
    have hcomp' : 65537 ^ (2 ^ 8) + 1 ∣ 2 * n := by simpa [hk] using hcomp
    have hp : Nat.Prime 2478250459649 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.pocklington_prime
        (p := 2478250459649) (F := 5799424) (R := 427327) (a := 3) [(2, 9), (47, 1), (241, 1)]
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hpdvd : 2478250459649 ∣ 65537 ^ (2 ^ 8) + 1 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.dvd_fermat_of_powMod
        (by decide) (by decide +kernel)
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.elim_depth
      hn hS hsmall hstep' hcomp' hp (by decide) hpdvd (by norm_num)
      (by decide +kernel : Nat.Prime 163) (by decide) (by decide) (by norm_num) (by decide)
  · have hstep' : ∀ x ∈ S, x ∣ 65537 ^ (2 ^ 9) + 1 → 2 ^ (9 + 16) ∣ x - 1 := by simpa [hk] using hstep
    have hcomp' : 65537 ^ (2 ^ 9) + 1 ∣ 2 * n := by simpa [hk] using hcomp
    have hp : Nat.Prime 70657 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.pocklington_prime
        (p := 70657) (F := 3072) (R := 23) (a := 7) [(2, 10), (3, 1)]
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hpdvd : 70657 ∣ 65537 ^ (2 ^ 9) + 1 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.dvd_fermat_of_powMod
        (by decide) (by decide +kernel)
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.elim_depth
      hn hS hsmall hstep' hcomp' hp (by decide) hpdvd (by norm_num)
      (by decide +kernel : Nat.Prime 103) (by decide) (by decide) (by norm_num) (by decide)
