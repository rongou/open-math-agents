import OMAReductions.R_oeis_a141229_R1

-- Step oeis-a141229.R1.H1: hypothesis H1 of reduction oeis-a141229.R1
-- Credit: @dr-jun

namespace OMA.P_oeis_a141229_R1_H1

open OMA.S_oeis_a141229 OMA.R_oeis_a141229_R1

private lemma gcd_mod_self (a m : ℕ) : Nat.gcd (a % m) m = Nat.gcd a m :=
  (Nat.gcd_rec m a).symm.trans (Nat.gcd_comm m a)

private lemma mem_coset_self {m x : ℕ} (hm : 0 < m) (hx : x < m) : x ∈ coset m x := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, ?_⟩
  simp [Nat.mod_eq_of_lt hx]

private lemma coprime_two_of_odd {m : ℕ} (hm : Odd m) : Nat.Coprime 2 m := by
  rw [Nat.coprime_comm]
  exact Nat.coprime_two_right.mpr hm

private lemma gcd_mul_pow_two_of_odd {m : ℕ} (hm : Odd m) (x j : ℕ) :
    Nat.gcd (x * 2 ^ j) m = Nat.gcd x m := by
  have hcop : Nat.Coprime (2 ^ j) m := (coprime_two_of_odd hm).pow_left j
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : Nat.gcd (x * 2 ^ j) m ∣ x * 2 ^ j := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (x * 2 ^ j) m ∣ m := Nat.gcd_dvd_right _ _
    have hcd : Nat.Coprime (Nat.gcd (x * 2 ^ j) m) (2 ^ j) :=
      (hcop.symm.coprime_dvd_left hd2)
    exact hcd.dvd_of_dvd_mul_right hd1
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

private lemma coset_gcd {m x y : ℕ} (hm : Odd m) (hy : y ∈ coset m x) :
    Nat.gcd y m = Nat.gcd x m := by
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  rw [gcd_mod_self, gcd_mul_pow_two_of_odd hm]

private lemma coset_ne_of_gcd_ne {m x y : ℕ} (hm : Odd m) (hx : x < m)
    (hgcd : Nat.gcd x m ≠ Nat.gcd y m) : coset m x ≠ coset m y := by
  intro heq
  have hm0 : 0 < m := hm.pos
  have hmem : x ∈ coset m y := heq ▸ mem_coset_self hm0 hx
  exact hgcd (coset_gcd hm hmem)

private lemma numCosets_of_inSeq {k : ℕ} (hk : InSeq k) :
    Odd k ∧ 1 < k ∧ numCosets k = 4 := by
  rcases hk with ⟨hkodd, hA⟩
  obtain ⟨m, rfl⟩ := hkodd
  have hk_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have heq : (2 * m + 1 - 1) / 2 = m := by omega
  rw [heq] at hA
  unfold A006694 at hA
  have hnum : numCosets (2 * m + 1) = 4 := by omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hnum1 : numCosets 1 = 4 := by simpa using hnum
    have hle : numCosets 1 ≤ 1 := by
      unfold numCosets
      exact Finset.card_image_le.trans (by simp)
    omega
  exact ⟨hk_odd, by omega, hnum⟩

private lemma two_dvd_prime_sub_one {p : ℕ} (hp : Odd p) : 2 ∣ p - 1 := by
  obtain ⟨k, rfl⟩ := hp
  exact ⟨k, by omega⟩

private lemma mod_eq_one_mul_pow_two_of_pow_mod {k L j : ℕ}
    (hk1 : 1 < k) (hpow : 2 ^ L % k = 1) :
    1 * 2 ^ j % k = 1 * 2 ^ (j % L) % k := by
  have hj : j = L * (j / L) + j % L := (Nat.div_add_mod j L).symm
  conv_lhs => rw [one_mul, hj, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ L) (j / L) k, hpow]
  simp [Nat.mod_eq_of_lt hk1]

private lemma prime_mod_p_cast_two_ne_zero {p : ℕ} (hp3 : 3 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private lemma inSeq_isPrimePow (k : ℕ) (hk : InSeq k) : IsPrimePow k := by
  obtain ⟨hkodd, hk1, hnum⟩ := numCosets_of_inSeq hk
  by_contra hnot
  have hk0 : k ≠ 0 := by omega
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  let a := k.factorization p
  let b := k / p ^ a
  have hfa : 1 ≤ a := (hp.dvd_iff_one_le_factorization hk0).mp hpk
  have hpow_dvd : p ^ a ∣ k := (hp.pow_dvd_iff_le_factorization hk0).mpr le_rfl
  have hmul_eq : p ^ a * b = k := Nat.mul_div_cancel' hpow_dvd
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at hmul_eq
    exact hk0 hmul_eq.symm
  have hb1 : b ≠ 1 := by
    intro hb
    rw [hb, mul_one] at hmul_eq
    apply hnot
    rw [← hmul_eq]
    exact hp.isPrimePow.pow (by omega)
  let q := b.minFac
  have hq : q.Prime := Nat.minFac_prime hb1
  have hqb : q ∣ b := Nat.minFac_dvd b
  have hbk : b ∣ k := ⟨p ^ a, by rw [mul_comm, hmul_eq]⟩
  have hqk : q ∣ k := hqb.trans hbk
  have hnpb : ¬ p ∣ b := by
    intro hpb
    obtain ⟨r, hr⟩ := hpb
    have hdvd_succ : p ^ (a + 1) ∣ k := ⟨r, by rw [pow_succ, ← hmul_eq, hr]; ring⟩
    have hle : a + 1 ≤ k.factorization p := (hp.pow_dvd_iff_le_factorization hk0).mp hdvd_succ
    omega
  have hpq : p ≠ q := by
    intro heq
    rw [← heq] at hqb
    exact hnpb hqb
  have hp_odd : Odd p := hkodd.of_dvd_nat hpk
  have hq_odd : Odd q := hkodd.of_dvd_nat hqk
  have hp3 : 3 ≤ p := by obtain ⟨a, ha⟩ := hp_odd; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by obtain ⟨c, hc⟩ := hq_odd; have := hq.two_le; omega
  have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have hpq_dvd : p * q ∣ k := hcop_pq.mul_dvd_of_dvd_of_dvd hpk hqk
  have hpq_le : p * q ≤ k := Nat.le_of_dvd (by omega) hpq_dvd
  rcases lt_or_eq_of_le hpq_le with hpq_lt | hk_eq
  · -- k has at least 5 distinct divisors: 1, p, q, p * q, k
    let D : Finset ℕ := {1, p, q, p * q, k}
    have h1_lt_p : 1 < p := by omega
    have h1_lt_q : 1 < q := by omega
    have hp_lt_pq : p < p * q := by nlinarith
    have hq_lt_pq : q < p * q := by nlinarith
    have hD_card : D.card = 5 := by
      dsimp only [D]
      rw [Finset.card_insert_of_notMem (by simp; omega)]
      rw [Finset.card_insert_of_notMem (by simp; omega)]
      rw [Finset.card_insert_of_notMem (by simp; omega)]
      rw [Finset.card_insert_of_notMem (by simp; omega)]
      simp
    let f : ℕ → Finset ℕ := fun d => coset k (d % k)
    have hD_sub : D.image f ⊆ (Finset.range k).image (coset k) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨d, hd, rfl⟩
      exact Finset.mem_image.mpr ⟨d % k, Finset.mem_range.mpr (Nat.mod_lt d hkodd.pos), rfl⟩
    have hf_inj : Set.InjOn f D := by
      intro d₁ hd₁ d₂ hd₂ heq
      have hdiv : ∀ d ∈ D, d ∣ k := by
        intro d hd
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact one_dvd k
        · exact hpk
        · exact hqk
        · exact hpq_dvd
        · exact dvd_rfl
      have h1 : Nat.gcd (d₁ % k) k = d₁ := by rw [gcd_mod_self]; exact Nat.gcd_eq_left (hdiv d₁ hd₁)
      have h2 : Nat.gcd (d₂ % k) k = d₂ := by rw [gcd_mod_self]; exact Nat.gcd_eq_left (hdiv d₂ hd₂)
      by_contra hne
      exact coset_ne_of_gcd_ne hkodd (Nat.mod_lt d₁ hkodd.pos) (by rw [h1, h2]; exact hne) heq
    have h5 : 5 ≤ numCosets k := by
      unfold numCosets
      calc 5 = D.card := hD_card.symm
        _ = (D.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ ((Finset.range k).image (coset k)).card := Finset.card_le_card hD_sub
    omega
  · -- k = p * q with p, q distinct odd primes
    have hk_pq : k = p * q := hk_eq.symm
    let a := (p - 1) / 2
    let b := (q - 1) / 2
    have ha_eq : p - 1 = 2 * a := by obtain ⟨t, ht⟩ := hp_odd; dsimp [a]; omega
    have hb_eq : q - 1 = 2 * b := by obtain ⟨t, ht⟩ := hq_odd; dsimp [b]; omega
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have hb1 : 1 ≤ b := by dsimp [b]; omega
    let L := a * (q - 1)
    have hL_pos : 0 < L := Nat.mul_pos (by omega) (by omega)
    have hL_lt : L < (p - 1) * (q - 1) := by
      dsimp [L]
      rw [ha_eq]
      nlinarith
    have hL_sym : L = (p - 1) * b := by
      dsimp [L]
      rw [ha_eq, hb_eq]
      ring
    have hp_dvd : p ∣ 2 ^ L - 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have h20 : (2 : ZMod p) ≠ 0 := prime_mod_p_cast_two_ne_zero hp3
      have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
      have hpow : (2 : ZMod p) ^ L = 1 := by
        rw [hL_sym, pow_mul, hflt, one_pow]
      have hsub0 : ((2 ^ L - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        rw [hpow, sub_self]
      exact (ZMod.natCast_eq_zero_iff (2 ^ L - 1) p).mp hsub0
    have hq_dvd : q ∣ 2 ^ L - 1 := by
      have : Fact q.Prime := ⟨hq⟩
      have h20 : (2 : ZMod q) ≠ 0 := prime_mod_p_cast_two_ne_zero hq3
      have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
      have hpow : (2 : ZMod q) ^ L = 1 := by
        dsimp [L]
        rw [mul_comm a (q - 1), pow_mul, hflt, one_pow]
      have hsub0 : ((2 ^ L - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        rw [hpow, sub_self]
      exact (ZMod.natCast_eq_zero_iff (2 ^ L - 1) q).mp hsub0
    have hk_dvd : k ∣ 2 ^ L - 1 := by
      rw [hk_pq]
      exact hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
    have h2L_mod : 2 ^ L % k = 1 := by
      obtain ⟨c, hc⟩ := hk_dvd
      have hpow_eq : 2 ^ L = k * c + 1 := by
        have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        omega
      rw [hpow_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hk1
    have hcos1_sub : coset k 1 ⊆ (Finset.range L).image (fun j => 1 * 2 ^ j % k) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      refine Finset.mem_image.mpr ⟨j % L, Finset.mem_range.mpr (Nat.mod_lt j hL_pos), ?_⟩
      exact (mod_eq_one_mul_pow_two_of_pow_mod hk1 h2L_mod).symm
    have hcos1_le : (coset k 1).card ≤ L :=
      (Finset.card_le_card hcos1_sub).trans (Finset.card_image_le.trans (Finset.card_range L).le)
    let U : Finset ℕ := (Finset.range k).filter k.Coprime
    have hU_card : U.card = (p - 1) * (q - 1) := by
      change Nat.totient k = (p - 1) * (q - 1)
      rw [hk_pq, Nat.totient_mul hcop_pq, Nat.totient_prime hp, Nat.totient_prime hq]
    have hlt_card : (coset k 1).card < U.card := by omega
    obtain ⟨x, hxU, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have hx_range : x ∈ Finset.range k := (Finset.mem_filter.mp hxU).1
    have hx_lt : x < k := Finset.mem_range.mp hx_range
    have hx_cop : k.Coprime x := (Finset.mem_filter.mp hxU).2
    have hgcd_x : Nat.gcd x k = 1 := by rw [Nat.gcd_comm]; exact hx_cop
    have hc_ne_1 : coset k x ≠ coset k 1 := by
      intro heq
      apply hxnot
      rw [← heq]
      exact mem_coset_self hkodd.pos hx_lt
    have hp_lt_k : p < k := by rw [hk_pq]; nlinarith
    have hq_lt_k : q < k := by rw [hk_pq]; nlinarith
    let C5 : Finset (Finset ℕ) := {coset k 1, coset k x, coset k p, coset k q, coset k 0}
    have hC5_sub : C5 ⊆ (Finset.range k).image (coset k) := by
      intro S hS
      simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hk1, rfl⟩
      · exact Finset.mem_image.mpr ⟨x, hx_range, rfl⟩
      · exact Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp_lt_k, rfl⟩
      · exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq_lt_k, rfl⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkodd.pos, rfl⟩
    have hgcd_1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
    have hgcd_p : Nat.gcd p k = p := Nat.gcd_eq_left hpk
    have hgcd_q : Nat.gcd q k = q := Nat.gcd_eq_left hqk
    have hgcd_0 : Nat.gcd 0 k = k := Nat.gcd_zero_left k
    have hC5_card : C5.card = 5 := by
      dsimp only [C5]
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_insert_of_notMem]
        · rw [Finset.card_insert_of_notMem]
          · rw [Finset.card_insert_of_notMem]
            · simp
            · simp only [Finset.mem_singleton]
              exact coset_ne_of_gcd_ne hkodd hq_lt_k (by rw [hgcd_q, hgcd_0]; omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact coset_ne_of_gcd_ne hkodd hp_lt_k (by rw [hgcd_p, hgcd_q]; exact hpq) h
            · exact coset_ne_of_gcd_ne hkodd hp_lt_k (by rw [hgcd_p, hgcd_0]; omega) h
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h)
          · exact coset_ne_of_gcd_ne hkodd hx_lt (by rw [hgcd_x, hgcd_p]; omega) h
          · exact coset_ne_of_gcd_ne hkodd hx_lt (by rw [hgcd_x, hgcd_q]; omega) h
          · exact coset_ne_of_gcd_ne hkodd hx_lt (by rw [hgcd_x, hgcd_0]; omega) h
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h)
        · exact hc_ne_1 h.symm
        · exact coset_ne_of_gcd_ne hkodd hk1 (by rw [hgcd_1, hgcd_p]; omega) h
        · exact coset_ne_of_gcd_ne hkodd hk1 (by rw [hgcd_1, hgcd_q]; omega) h
        · exact coset_ne_of_gcd_ne hkodd hk1 (by rw [hgcd_1, hgcd_0]; omega) h
    have h5 : 5 ≤ numCosets k := by
      unfold numCosets
      calc 5 = C5.card := hC5_card.symm
        _ ≤ ((Finset.range k).image (coset k)).card := Finset.card_le_card hC5_sub
    omega

private lemma inSeq_cube_inA001122 (p : ℕ) (hp : p.Prime) (hseq : InSeq (p ^ 3)) :
    InA001122 p := by
  obtain ⟨hkodd, hk1, hnum⟩ := numCosets_of_inSeq hseq
  have hp_odd : Odd p := hkodd.of_dvd_nat ⟨p ^ 2, by ring⟩
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hp2_lt : p ^ 2 < p ^ 3 := by nlinarith
  have hp1_lt : p < p ^ 3 := by nlinarith
  let C : Finset (Finset ℕ) := (Finset.range (p ^ 3)).image (coset (p ^ 3))
  let S4 : Finset (Finset ℕ) :=
    {coset (p ^ 3) 1, coset (p ^ 3) p, coset (p ^ 3) (p ^ 2), coset (p ^ 3) 0}
  have hS4_sub : S4 ⊆ C := by
    intro S hS
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hk1, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp1_lt, rfl⟩
    · exact Finset.mem_image.mpr ⟨p ^ 2, Finset.mem_range.mpr hp2_lt, rfl⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkodd.pos, rfl⟩
  have hg1 : Nat.gcd 1 (p ^ 3) = 1 := Nat.gcd_one_left _
  have hgp : Nat.gcd p (p ^ 3) = p := Nat.gcd_eq_left ⟨p ^ 2, by ring⟩
  have hgp2 : Nat.gcd (p ^ 2) (p ^ 3) = p ^ 2 := Nat.gcd_eq_left ⟨p, by ring⟩
  have hg0 : Nat.gcd 0 (p ^ 3) = p ^ 3 := Nat.gcd_zero_left _
  have hS4_card : S4.card = 4 := by
    dsimp only [S4]
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_insert_of_notMem]
        · simp
        · simp only [Finset.mem_singleton]
          exact coset_ne_of_gcd_ne hkodd hp2_lt (by rw [hgp2, hg0]; omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact coset_ne_of_gcd_ne hkodd hp1_lt (by rw [hgp, hgp2]; nlinarith) h
        · exact coset_ne_of_gcd_ne hkodd hp1_lt (by rw [hgp, hg0]; omega) h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact coset_ne_of_gcd_ne hkodd hk1 (by rw [hg1, hgp]; omega) h
      · exact coset_ne_of_gcd_ne hkodd hk1 (by rw [hg1, hgp2]; nlinarith) h
      · exact coset_ne_of_gcd_ne hkodd hk1 (by rw [hg1, hg0]; omega) h
  have hC_card : C.card = 4 := hnum
  have hS4_eq : S4 = C := Finset.eq_of_subset_of_card_le hS4_sub (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have h20 : (2 : ZMod p) ≠ 0 := prime_mod_p_cast_two_ne_zero hp3
  have hsurj_pow : ∀ a : ℕ, 1 ≤ a → a < p → ∃ j : ℕ, (2 : ZMod p) ^ j = (a : ZMod p) := by
    intro a ha1 hap
    have hx_lt : a * p ^ 2 < p ^ 3 := by
      calc a * p ^ 2 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right hap (by positivity)
        _ = p ^ 3 := by ring
    have hcop_ap : Nat.Coprime a p := ((hp.coprime_iff_not_dvd).mpr (fun hd => by
      have := Nat.le_of_dvd ha1 hd; omega)).symm
    have hgcd_x : Nat.gcd (a * p ^ 2) (p ^ 3) = p ^ 2 := by
      have hp3_eq : p ^ 3 = p * p ^ 2 := by ring
      rw [hp3_eq, Nat.gcd_mul_right, Nat.gcd_comm, hcop_ap.symm, one_mul]
    have hmemC : coset (p ^ 3) (a * p ^ 2) ∈ C :=
      Finset.mem_image.mpr ⟨a * p ^ 2, Finset.mem_range.mpr hx_lt, rfl⟩
    rw [← hS4_eq] at hmemC
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hmemC
    have hcos_eq : coset (p ^ 3) (a * p ^ 2) = coset (p ^ 3) (p ^ 2) := by
      rcases hmemC with h | h | h | h
      · exfalso; exact coset_ne_of_gcd_ne hkodd hx_lt (by rw [hgcd_x, hg1]; nlinarith) h
      · exfalso; exact coset_ne_of_gcd_ne hkodd hx_lt (by rw [hgcd_x, hgp]; nlinarith) h
      · exact h
      · exfalso; exact coset_ne_of_gcd_ne hkodd hx_lt (by rw [hgcd_x, hg0]; omega) h
    have hx_in : a * p ^ 2 ∈ coset (p ^ 3) (p ^ 2) :=
      hcos_eq ▸ mem_coset_self hkodd.pos hx_lt
    rcases Finset.mem_image.mp hx_in with ⟨j, _, hj⟩
    have hmod_mul : p ^ 2 * (2 ^ j % p) = p ^ 2 * a := by
      have hp3_eq : p ^ 3 = p ^ 2 * p := by ring
      rw [← Nat.mul_mod_mul_left, ← hp3_eq, hj, mul_comm]
    have hmod_eq : 2 ^ j % p = a := Nat.eq_of_mul_eq_mul_left (by positivity) hmod_mul
    refine ⟨j, ?_⟩
    have hpow_cast : (2 : ZMod p) ^ j = ((2 ^ j : ℕ) : ZMod p) := by push_cast; rfl
    rw [hpow_cast, ← ZMod.natCast_mod (2 ^ j) p, hmod_eq]
  let t := orderOf (2 : ZMod p)
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
  have ht_dvd : t ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have ht_le : t ≤ p - 1 := Nat.le_of_dvd (by omega) ht_dvd
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun ht0 => by
    have : p - 1 = 0 := by simpa [ht0] using ht_dvd
    omega)
  let Pows : Finset (ZMod p) := (Finset.range t).image (fun j => (2 : ZMod p) ^ j)
  let Nonzero : Finset (ZMod p) := (Finset.Ico 1 p : Finset ℕ).image (fun a : ℕ => (a : ZMod p))
  have hsub : Nonzero ⊆ Pows := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [Finset.mem_Ico] at ha
    obtain ⟨j, hj⟩ := hsurj_pow a ha.1 ha.2
    refine Finset.mem_image.mpr ⟨j % t, Finset.mem_range.mpr (Nat.mod_lt j ht_pos), ?_⟩
    rw [← hj]
    have hj_split : j = t * (j / t) + j % t := (Nat.div_add_mod j t).symm
    conv_rhs => rw [hj_split, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hNonzero_inj : Set.InjOn (fun a : ℕ => (a : ZMod p)) ((Finset.Ico 1 p : Finset ℕ) : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have hval := congrArg ZMod.val heq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hval
    exact hval
  have hp_sub_le : p - 1 ≤ t := by
    calc p - 1 = (Finset.Ico 1 p).card := (Nat.card_Ico 1 p).symm
      _ = Nonzero.card := by
        dsimp only [Nonzero]
        exact (Finset.card_image_of_injOn hNonzero_inj).symm
      _ ≤ Pows.card := Finset.card_le_card hsub
      _ ≤ (Finset.range t).card := Finset.card_image_le
      _ = t := Finset.card_range t
  exact ⟨hp, by omega⟩

end OMA.P_oeis_a141229_R1_H1

theorem OMA.solution : OMA.R_oeis_a141229_R1.H1 :=
  ⟨OMA.P_oeis_a141229_R1_H1.inSeq_isPrimePow, OMA.P_oeis_a141229_R1_H1.inSeq_cube_inA001122⟩
