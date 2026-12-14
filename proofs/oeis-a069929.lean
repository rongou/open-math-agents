import OMAStatements.S_oeis_a069929
open Finset

namespace OMA.S_oeis_a069929

open Finset Filter Topology

/-! ## Step 1: Counting cube roots of `-1` modulo `d` -/

private def rho (d : ℕ) : ℕ :=
  ((range d).filter fun r => d ∣ r ^ 3 + 1).card

private lemma dvd_cube_add_one_mod {d r : ℕ} (h : d ∣ r ^ 3 + 1) : d ∣ (r % d) ^ 3 + 1 := by
  have hm : r % d ≡ r [MOD d] := Nat.mod_modEq r d
  have h3 : (r % d) ^ 3 + 1 ≡ r ^ 3 + 1 [MOD d] := (hm.pow 3).add_right 1
  exact (Nat.ModEq.dvd_iff h3 dvd_rfl).mpr h

private lemma rho_mul_coprime_le {a b : ℕ} (hab : Nat.Coprime a b) :
    rho (a * b) ≤ rho a * rho b := by
  by_cases ha : a = 0
  · subst ha; simp [rho]
  by_cases hb : b = 0
  · subst hb; simp [rho]
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  unfold rho
  rw [← card_product]
  refine card_le_card_of_injOn (fun r => (r % a, r % b)) ?_ ?_
  · intro r hr
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hr ⊢
    rcases hr with ⟨_, hdvd⟩
    refine ⟨⟨Nat.mod_lt r ha0, dvd_cube_add_one_mod (dvd_trans (dvd_mul_right a b) hdvd)⟩,
      ⟨Nat.mod_lt r hb0, dvd_cube_add_one_mod (dvd_trans (dvd_mul_left b a) hdvd)⟩⟩
  · intro r₁ h₁ r₂ h₂ heq
    simp only [mem_coe, mem_filter, mem_range] at h₁ h₂
    have hma : r₁ % a = r₂ % a := congrArg Prod.fst heq
    have hmb : r₁ % b = r₂ % b := congrArg Prod.snd heq
    have hmodeq : ∀ {x y : ℕ}, x ≤ y → y < a * b → x % a = y % a → x % b = y % b → x = y := by
      intro x y hxy hylt hxa hxb
      have hda : a ∣ y - x := by
        have h1 : x ≡ y [MOD a] := hxa
        have h2 := (Nat.modEq_iff_dvd' hxy).mp h1
        exact h2
      have hdb : b ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hxb
      have hdab : a * b ∣ y - x := hab.mul_dvd_of_dvd_of_dvd hda hdb
      have hlt : y - x < a * b := by omega
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdab hlt
      omega
    rcases le_total r₁ r₂ with hle | hle
    · exact hmodeq hle h₂.1 hma hmb
    · exact (hmodeq hle h₁.1 hma.symm hmb.symm).symm

private lemma rho_two_pow_le (e : ℕ) : rho (2 ^ e) ≤ 3 := by
  unfold rho
  have hsub : ((range (2 ^ e)).filter fun r => 2 ^ e ∣ r ^ 3 + 1) ⊆ {2 ^ e - 1} := by
    intro r hr
    simp only [mem_filter, mem_range, mem_singleton] at hr ⊢
    rcases hr with ⟨hrlt, hdvd⟩
    have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    have hzdvd : ((2 ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 3 + 1 := by exact_mod_cast hdvd
    have hfac : (r : ℤ) ^ 3 + 1 = ((r : ℤ) + 1) * ((r : ℤ) ^ 2 - r + 1) := by ring
    rw [hfac] at hzdvd
    have hcop : IsCoprime ((2 ^ e : ℕ) : ℤ) ((r : ℤ) ^ 2 - r + 1) := by
      have hodd : ¬ (2 : ℤ) ∣ ((r : ℤ) ^ 2 - r + 1) := by
        intro ⟨t, ht⟩
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : ((k + k : ℕ) : ℤ) ^ 2 - ((k + k : ℕ) : ℤ) + 1 = 2 * (2 * (k : ℤ) ^ 2 - k) + 1 := by push_cast; ring
          omega
        · have : ((2 * k + 1 : ℕ) : ℤ) ^ 2 - ((2 * k + 1 : ℕ) : ℤ) + 1 = 2 * (2 * (k : ℤ) ^ 2 + k) + 1 := by push_cast; ring
          omega
      have hp2 : Prime (2 : ℤ) := Int.prime_two
      have hc2 : IsCoprime (2 : ℤ) ((r : ℤ) ^ 2 - r + 1) := hp2.coprime_iff_not_dvd.mpr hodd
      simpa using hc2.pow_left (m := e)
    have h1 : ((2 ^ e : ℕ) : ℤ) ∣ (r : ℤ) + 1 := hcop.dvd_of_dvd_mul_right hzdvd
    have h1n : 2 ^ e ∣ r + 1 := by exact_mod_cast h1
    have hle : 2 ^ e ≤ r + 1 := Nat.le_of_dvd (by omega) h1n
    omega
  exact (card_le_card hsub).trans (by simp)

private lemma rho_three_pow_le (e : ℕ) (he : 1 ≤ e) : rho (3 ^ e) ≤ 3 := by
  unfold rho
  by_cases he1 : e = 1
  · subst he1
    have hsub : ((range (3 ^ 1)).filter fun r => 3 ^ 1 ∣ r ^ 3 + 1) ⊆ range 3 :=
      filter_subset _ _
    exact (card_le_card hsub).trans (by simp)
  · have he2 : 2 ≤ e := by omega
    have hsub : ((range (3 ^ e)).filter fun r => 3 ^ e ∣ r ^ 3 + 1) ⊆
        {3 ^ (e - 1) - 1, 2 * 3 ^ (e - 1) - 1, 3 * 3 ^ (e - 1) - 1} := by
      intro r hr
      simp only [mem_filter, mem_range, mem_insert, mem_singleton] at hr ⊢
      rcases hr with ⟨hrlt, hdvd⟩
      have h3dvd : 3 ∣ r ^ 3 + 1 := dvd_trans (dvd_pow_self 3 (by omega : e ≠ 0)) hdvd
      have hr3 : 3 ∣ r + 1 := by
        have hm : r % 3 < 3 := Nat.mod_lt r (by decide)
        have h3m := dvd_cube_add_one_mod h3dvd
        interval_cases h : r % 3 <;> omega
      rcases hr3 with ⟨t, ht⟩
      have hzdvd : ((3 ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 3 + 1 := by exact_mod_cast hdvd
      have hr_int : (r : ℤ) = 3 * (t : ℤ) - 1 := by omega
      have hfac : (r : ℤ) ^ 3 + 1 = 3 * (3 * (t : ℤ)) * (3 * (t : ℤ) ^ 2 - 3 * (t : ℤ) + 1) := by
        rw [hr_int]; ring
      rw [hfac] at hzdvd
      have hnot3 : ¬ (3 : ℤ) ∣ (3 * (t : ℤ) ^ 2 - 3 * (t : ℤ) + 1) := by
        intro ⟨u, hu⟩; omega
      have hp3 : Prime (3 : ℤ) := Int.prime_three
      have hcop : IsCoprime ((3 ^ e : ℕ) : ℤ) (3 * (t : ℤ) ^ 2 - 3 * (t : ℤ) + 1) := by
        simpa using (hp3.coprime_iff_not_dvd.mpr hnot3).pow_left (m := e)
      have hd1 : ((3 ^ e : ℕ) : ℤ) ∣ 3 * (3 * (t : ℤ)) := hcop.dvd_of_dvd_mul_right hzdvd
      have hd1n : 3 ^ e ∣ 3 * (r + 1) := by
        have : (3 * (3 * (t : ℤ))) = ((3 * (r + 1) : ℕ) : ℤ) := by push_cast; omega
        rw [this] at hd1; exact_mod_cast hd1
      have hpow_eq : 3 ^ e = 3 * 3 ^ (e - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he]
      rw [hpow_eq] at hd1n hrlt
      have hd2 : 3 ^ (e - 1) ∣ r + 1 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd1n
      rcases hd2 with ⟨q, hq⟩
      have hpow_pos : 1 ≤ 3 ^ (e - 1) := Nat.one_le_pow _ 3 (by decide)
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hq_le : q ≤ 3 := by nlinarith
      interval_cases q
      · left; omega
      · right; left; omega
      · right; right; omega
    exact (card_le_card hsub).trans (by
      have h1 := card_insert_le (3 ^ (e - 1) - 1) ({2 * 3 ^ (e - 1) - 1, 3 * 3 ^ (e - 1) - 1} : Finset ℕ)
      have h2 := card_insert_le (2 * 3 ^ (e - 1) - 1) ({3 * 3 ^ (e - 1) - 1} : Finset ℕ)
      have h3 : ({3 * 3 ^ (e - 1) - 1} : Finset ℕ).card = 1 := card_singleton _
      omega)

private lemma rho_prime_ge5_pow_le {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (he : 1 ≤ e) : rho (p ^ e) ≤ 3 := by
  unfold rho
  let S : Finset ℕ := (range (p ^ e)).filter fun r => p ^ e ∣ r ^ 3 + 1
  let S1 : Finset ℕ := S.filter fun (r : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) + 1
  let S2 : Finset ℕ := S.filter fun (r : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 - (r : ℤ) + 1
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_dvd_3 : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have hnat : p ∣ 3 := by exact_mod_cast h
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hnat
    have := hp.two_le; omega
  have hp_not_dvd_2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hnat : p ∣ 2 := by exact_mod_cast h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
    have := hp.two_le; omega
  have hcover : S ⊆ S1 ∪ S2 := by
    intro r hr
    rw [mem_union]
    have hzdvd : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 3 + 1 := by
      exact_mod_cast (mem_filter.mp hr).2
    have hfac : (r : ℤ) ^ 3 + 1 = ((r : ℤ) + 1) * ((r : ℤ) ^ 2 - r + 1) := by ring
    rw [hfac] at hzdvd
    by_cases hp_r1 : (p : ℤ) ∣ (r : ℤ) + 1
    · left
      refine mem_filter.mpr ⟨hr, ?_⟩
      have hnot_q : ¬ (p : ℤ) ∣ ((r : ℤ) ^ 2 - r + 1) := by
        intro hq
        have h3 : ((r : ℤ) ^ 2 - r + 1) - ((r : ℤ) + 1) * ((r : ℤ) - 2) = 3 := by ring
        have : (p : ℤ) ∣ 3 := h3 ▸ dvd_sub hq (dvd_mul_of_dvd_left hp_r1 _)
        exact hp_not_dvd_3 this
      have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((r : ℤ) ^ 2 - r + 1) := by
        simpa using (hp_int.coprime_iff_not_dvd.mpr hnot_q).pow_left (m := e)
      exact hcop.dvd_of_dvd_mul_right hzdvd
    · right
      refine mem_filter.mpr ⟨hr, ?_⟩
      have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((r : ℤ) + 1) := by
        simpa using (hp_int.coprime_iff_not_dvd.mpr hp_r1).pow_left (m := e)
      exact hcop.dvd_of_dvd_mul_left hzdvd
  have hS1 : S1.card ≤ 1 := by
    have hsub : S1 ⊆ {p ^ e - 1} := by
      intro r hr
      simp only [S1, S, mem_filter, mem_range, mem_singleton] at hr ⊢
      have h1n : p ^ e ∣ r + 1 := by exact_mod_cast hr.2
      have hle : p ^ e ≤ r + 1 := Nat.le_of_dvd (by omega) h1n
      omega
    exact (card_le_card hsub).trans (by simp)
  have hS2 : S2.card ≤ 2 := by
    by_cases hemp : S2 = ∅
    · rw [hemp]; simp
    · obtain ⟨r₀, hr0⟩ := nonempty_iff_ne_empty.mpr hemp
      have hr0_lt : r₀ < p ^ e := (mem_range.mp (mem_filter.mp (mem_filter.mp hr0).1).1)
      have hr0_dvd : ((p ^ e : ℕ) : ℤ) ∣ (r₀ : ℤ) ^ 2 - r₀ + 1 := (mem_filter.mp hr0).2
      have hsub : S2 ⊆ {r₀, if r₀ ≤ 1 then 1 - r₀ else p ^ e + 1 - r₀} := by
        intro r hr
        simp only [mem_insert, mem_singleton]
        have hr_lt : r < p ^ e := (mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1)
        have hr_dvd : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 - r + 1 := (mem_filter.mp hr).2
        have hdiff : ((p ^ e : ℕ) : ℤ) ∣ ((r : ℤ) - r₀) * ((r : ℤ) + r₀ - 1) := by
          have heq : ((r : ℤ) ^ 2 - r + 1) - ((r₀ : ℤ) ^ 2 - r₀ + 1) =
              ((r : ℤ) - r₀) * ((r : ℤ) + r₀ - 1) := by ring
          rw [← heq]; exact dvd_sub hr_dvd hr0_dvd
        by_cases h1 : (p : ℤ) ∣ (r : ℤ) - r₀
        · left
          have hnot2 : ¬ (p : ℤ) ∣ ((r : ℤ) + r₀ - 1) := by
            intro h2
            have hsum : ((r : ℤ) + r₀ - 1) + ((r : ℤ) - r₀) = 2 * (r : ℤ) - 1 := by ring
            have h2r : (p : ℤ) ∣ 2 * (r : ℤ) - 1 := hsum ▸ dvd_add h2 h1
            have hp_r : (p : ℤ) ∣ (r : ℤ) ^ 2 - r + 1 :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) hr_dvd
            have h3eq : 4 * ((r : ℤ) ^ 2 - r + 1) - (2 * (r : ℤ) - 1) * (2 * (r : ℤ) - 1) = 3 := by ring
            have : (p : ℤ) ∣ 3 := h3eq ▸ dvd_sub (dvd_mul_of_dvd_right hp_r 4) (dvd_mul_of_dvd_left h2r _)
            exact hp_not_dvd_3 this
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((r : ℤ) + r₀ - 1) := by
            simpa using (hp_int.coprime_iff_not_dvd.mpr hnot2).pow_left (m := e)
          have hd : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) - r₀ := hcop.dvd_of_dvd_mul_right hdiff
          rcases hd with ⟨q, hq⟩
          have hr_ltz : (r : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hr_lt
          have hr0_ltz : (r₀ : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hr0_lt
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          omega
        · right
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((r : ℤ) - r₀) := by
            simpa using (hp_int.coprime_iff_not_dvd.mpr h1).pow_left (m := e)
          have hd : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) + r₀ - 1 := hcop.dvd_of_dvd_mul_left hdiff
          rcases hd with ⟨q, hq⟩
          have hr_ltz : (r : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hr_lt
          have hr0_ltz : (r₀ : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hr0_lt
          have hpe2 : (2 : ℤ) ≤ ((p ^ e : ℕ) : ℤ) := by
            exact_mod_cast (le_trans hp.two_le (Nat.le_self_pow (by omega) p))
          have hq_cases : q = 0 ∨ q = 1 := by
            have hqlo : 0 ≤ q := by nlinarith
            have hqhi : q < 2 := by nlinarith
            omega
          rcases hq_cases with rfl | rfl
          · split_ifs <;> omega
          · split_ifs <;> omega
      exact (card_le_card hsub).trans (by
        have h1 := card_insert_le r₀ ({if r₀ ≤ 1 then 1 - r₀ else p ^ e + 1 - r₀} : Finset ℕ)
        have h2 : ({if r₀ ≤ 1 then 1 - r₀ else p ^ e + 1 - r₀} : Finset ℕ).card = 1 := card_singleton _
        omega)
  calc S.card ≤ (S1 ∪ S2).card := card_le_card hcover
    _ ≤ S1.card + S2.card := card_union_le S1 S2
    _ ≤ 3 := by omega

private lemma rho_prime_pow_le {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) : rho (p ^ e) ≤ 3 := by
  by_cases h2 : p = 2
  · subst h2; exact rho_two_pow_le e
  · by_cases h3 : p = 3
    · subst h3; exact rho_three_pow_le e he
    · exact rho_prime_ge5_pow_le hp h2 h3 he

private lemma rho_le_three_pow_primeFactors (d : ℕ) (hd : 1 ≤ d) :
    rho d ≤ 3 ^ d.primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have h1 : rho 1 ≤ 1 := by
        unfold rho; exact (card_filter_le _ _).trans (by simp)
      simpa using h1
    · have hd2 : 2 ≤ d := by omega
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      let e := d.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
      let m := d / p ^ e
      have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
      have hd_eq : d = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        have hd0 : d = 0 := by rw [hd_eq, hm0, mul_zero]
        omega
      have hcop : Nat.Coprime (p ^ e) m := by
        have hnot : ¬ p ∣ m := by
          intro hpm
          have : p ^ (e + 1) ∣ d := by
            rw [hd_eq, pow_succ]
            rcases hpm with ⟨t, ht⟩
            exact ⟨t, by rw [ht]; ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
      have hm_lt : m < d := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hpf : d.primeFactors = insert p m.primeFactors := by
        rw [hd_eq, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        have hpm := Nat.dvd_of_mem_primeFactors hmem
        have : p ∣ p ^ e := dvd_pow_self p (by omega)
        have := Nat.dvd_gcd this hpm
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have hcard : d.primeFactors.card = m.primeFactors.card + 1 := by
        rw [hpf, card_insert_of_notMem hp_not_m]
      have h1 : rho d ≤ rho (p ^ e) * rho m := hd_eq ▸ rho_mul_coprime_le hcop
      have h2 : rho (p ^ e) ≤ 3 := rho_prime_pow_le hp he
      have h3 : rho m ≤ 3 ^ m.primeFactors.card := ih m hm_lt hm_pos
      rw [hcard, pow_succ']
      exact h1.trans (Nat.mul_le_mul h2 h3)

private lemma rho_pow_le (t d : ℕ) (hd : 1 ≤ d) :
    rho d ^ t ≤ (3 ^ t) ^ (3 ^ t) * d := by
  have h1 : rho d ^ t ≤ (3 ^ t) ^ d.primeFactors.card := by
    calc rho d ^ t ≤ (3 ^ d.primeFactors.card) ^ t := Nat.pow_le_pow_left (rho_le_three_pow_primeFactors d hd) t
      _ = (3 ^ t) ^ d.primeFactors.card := by rw [← pow_mul, ← pow_mul, mul_comm]
  let Psmall := d.primeFactors.filter (· < 3 ^ t)
  let Plarge := d.primeFactors.filter (fun p => ¬ p < 3 ^ t)
  have hpart : d.primeFactors.card = Psmall.card + Plarge.card := by
    have hunion : d.primeFactors = Psmall ∪ Plarge := by
      ext p; simp only [Psmall, Plarge, mem_union, mem_filter]
      exact ⟨fun hp => by by_cases h : p < 3 ^ t; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩,
        fun h => h.elim (fun h => h.1) (fun h => h.1)⟩
    have hdisj : Disjoint Psmall Plarge := by
      rw [disjoint_left]
      intro p h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hunion, card_union_of_disjoint hdisj]
  have hsmall : Psmall.card ≤ 3 ^ t := by
    have hsub : Psmall ⊆ range (3 ^ t) := fun p hp =>
      mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card hsub).trans (by simp)
  have hlarge : (3 ^ t) ^ Plarge.card ≤ d := by
    have hprod1 : (3 ^ t) ^ Plarge.card = ∏ _p ∈ Plarge, (3 ^ t) := by
      rw [prod_const]
    have hprod2 : ∏ p ∈ Plarge, (3 ^ t) ≤ ∏ p ∈ Plarge, p ^ d.factorization p := by
      refine prod_le_prod' fun p hp => ?_
      simp only [Plarge, mem_filter] at hp
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp.1
      have he : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd hprime (by omega) hpd
      calc 3 ^ t ≤ p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ d.factorization p := Nat.pow_le_pow_right hprime.pos he
    have hprod3 : ∏ p ∈ Plarge, p ^ d.factorization p ≤ ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hprod_eq : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
      rw [← Nat.support_factorization d]
      exact Nat.prod_factorization_pow_eq_self (by omega)
    rw [hprod1]
    exact hprod2.trans (hprod3.trans (le_of_eq hprod_eq))
  calc rho d ^ t ≤ (3 ^ t) ^ d.primeFactors.card := h1
    _ = (3 ^ t) ^ Psmall.card * (3 ^ t) ^ Plarge.card := by rw [hpart, pow_add]
    _ ≤ (3 ^ t) ^ (3 ^ t) * d :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hsmall) hlarge

private lemma exists_rho_pow_bound (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, ∀ d : ℕ, 1 ≤ d → rho d ^ t ≤ C ^ t * d := by
  refine ⟨(3 ^ t) ^ (3 ^ t), fun d hd => ?_⟩
  have h1 := rho_pow_le t d hd
  have h2 : (3 ^ t) ^ (3 ^ t) ≤ ((3 ^ t) ^ (3 ^ t)) ^ t := Nat.le_self_pow (by omega) _
  exact h1.trans (Nat.mul_le_mul_right d h2)

/-! ## Step 2: Elementary `O(N)` bound on `∑_{m=1}^N a(m)` -/

private lemma count_sols_le_period {d N : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter fun m => d ∣ m ^ 3 + 1).card ≤ (N / d + 1) * rho d := by
  unfold rho
  rw [← card_range (N / d + 1), ← card_product]
  refine card_le_card_of_injOn (fun m => (m / d, m % d)) ?_ ?_
  · intro m hm
    simp only [mem_coe, mem_filter, mem_Icc, mem_product,
        mem_range] at hm ⊢
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2),
      Nat.mod_lt m (by omega), dvd_cube_add_one_mod hm.2⟩
  · intro m₁ _ m₂ _ heq
    have h1 : m₁ / d = m₂ / d := congrArg Prod.fst heq
    have h2 : m₁ % d = m₂ % d := congrArg Prod.snd heq
    rw [← Nat.div_add_mod m₁ d, ← Nat.div_add_mod m₂ d, h1, h2]

private lemma sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    cases M with
    | zero => simp
    | succ M =>
      have hIcc : Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      -- Stronger telescoping invariant: `∑_{k=1}^{M+1} 1/k^2 ≤ 2 - 1/(M+1)`
      have hstrong : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simp; norm_num
          | succ m =>
            have hI : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hI, sum_insert (by simp)]
            have hprev := ihm (by omega)
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
            have hstep : (1 : ℝ) / (((m : ℝ) + 2) ^ 2) ≤
                1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
              rw [div_sub_div _ _ (ne_of_gt hm1) (ne_of_gt hm2), div_le_div_iff₀ (sq_pos_of_pos hm2) (mul_pos hm1 hm2)]
              nlinarith
            push_cast at hprev ⊢
            have h11 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
            rw [h11]
            linarith
      have h := hstrong (M + 2) (by omega)
      have hpos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
      linarith [one_div_pos.mpr hpos]

private lemma pc_quotient_step {N q a₁ b₁ a₂ b₂ : ℕ}
    (hN : 1 ≤ N) (hq_ge2 : 2 ≤ q) (hb21 : 1 ≤ b₂) (hb2N : b₂ ≤ N)
    (ha1N : N ^ 2 < a₁ ^ 3) (ha12 : a₁ < a₂)
    (eq1 : q * (a₁ ^ 3 + 1) = b₁ ^ 3 + 1) (eq2 : q * (a₂ ^ 3 + 1) = b₂ ^ 3 + 1) : False := by
  have e1 : (b₁ : ℤ) ^ 3 = (q : ℤ) * (a₁ : ℤ) ^ 3 + (q : ℤ) - 1 := by
    have : ((q * (a₁ ^ 3 + 1) : ℕ) : ℤ) = ((b₁ ^ 3 + 1 : ℕ) : ℤ) := by exact_mod_cast eq1
    push_cast at this; linarith
  have e2 : (b₂ : ℤ) ^ 3 = (q : ℤ) * (a₂ : ℤ) ^ 3 + (q : ℤ) - 1 := by
    have : ((q * (a₂ ^ 3 + 1) : ℕ) : ℤ) = ((b₂ ^ 3 + 1 : ℕ) : ℤ) := by exact_mod_cast eq2
    push_cast at this; linarith
  have hident : ((b₁ * a₂ : ℕ) : ℤ) ^ 3 - ((b₂ * a₁ : ℕ) : ℤ) ^ 3 =
      ((q : ℤ) - 1) * ((a₂ : ℤ) ^ 3 - (a₁ : ℤ) ^ 3) := by
    push_cast
    rw [mul_pow, mul_pow, e1, e2]
    ring
  have ha3_lt : (a₁ : ℤ) ^ 3 < (a₂ : ℤ) ^ 3 := by
    have := Nat.pow_lt_pow_left ha12 (by decide : 3 ≠ 0); exact_mod_cast this
  have hpos_rhs : (0 : ℤ) < ((q : ℤ) - 1) * ((a₂ : ℤ) ^ 3 - (a₁ : ℤ) ^ 3) :=
    mul_pos (by omega) (by linarith)
  have hgt : b₂ * a₁ < b₁ * a₂ := by
    by_contra hle
    have : ((b₁ * a₂ : ℕ) : ℤ) ^ 3 ≤ ((b₂ * a₁ : ℕ) : ℤ) ^ 3 := by
      have := Nat.pow_le_pow_left (show b₁ * a₂ ≤ b₂ * a₁ by omega) 3; exact_mod_cast this
    linarith
  have hlo : 3 * ((b₂ * a₁ : ℕ) : ℤ) ^ 2 <
      ((b₁ * a₂ : ℕ) : ℤ) ^ 3 - ((b₂ * a₁ : ℕ) : ℤ) ^ 3 := by
    have hge1 : ((b₂ * a₁ : ℕ) : ℤ) + 1 ≤ ((b₁ * a₂ : ℕ) : ℤ) := by exact_mod_cast hgt
    have hcube : (((b₂ * a₁ : ℕ) : ℤ) + 1) ^ 3 ≤ ((b₁ * a₂ : ℕ) : ℤ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge1 3
    have hexp : (((b₂ * a₁ : ℕ) : ℤ) + 1) ^ 3 - ((b₂ * a₁ : ℕ) : ℤ) ^ 3 =
        3 * ((b₂ * a₁ : ℕ) : ℤ) ^ 2 + 3 * ((b₂ * a₁ : ℕ) : ℤ) + 1 := by ring
    have hnn : (0 : ℤ) ≤ ((b₂ * a₁ : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  have hhi : ((q : ℤ) - 1) * ((a₂ : ℤ) ^ 3 - (a₁ : ℤ) ^ 3) < (b₂ : ℤ) ^ 3 := by
    have ha1_pos : (0 : ℤ) ≤ (a₁ : ℤ) ^ 3 := by positivity
    have ha2_pos : (0 : ℤ) ≤ (a₂ : ℤ) ^ 3 := by positivity
    have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
    have hprod1 : (0 : ℤ) ≤ ((q : ℤ) - 1) * (a₁ : ℤ) ^ 3 := mul_nonneg (le_of_lt hq1) ha1_pos
    have hexp : ((q : ℤ) - 1) * ((a₂ : ℤ) ^ 3 - (a₁ : ℤ) ^ 3) =
        (b₂ : ℤ) ^ 3 - (a₂ : ℤ) ^ 3 - ((q : ℤ) - 1) * (a₁ : ℤ) ^ 3 - ((q : ℤ) - 1) := by linarith
    linarith
  have h3 : 3 * (b₂ : ℤ) ^ 2 * (a₁ : ℤ) ^ 2 < (b₂ : ℤ) ^ 3 := by
    have hmul : ((b₂ * a₁ : ℕ) : ℤ) ^ 2 = (b₂ : ℤ) ^ 2 * (a₁ : ℤ) ^ 2 := by push_cast; ring
    linarith
  have h3a : 3 * a₁ ^ 2 < b₂ := by
    have hb2_sq : (0 : ℤ) < (b₂ : ℤ) ^ 2 := by positivity
    have hfac : (b₂ : ℤ) ^ 2 * (3 * (a₁ : ℤ) ^ 2) < (b₂ : ℤ) ^ 2 * (b₂ : ℤ) := by linarith
    have : 3 * (a₁ : ℤ) ^ 2 < (b₂ : ℤ) := lt_of_mul_lt_mul_left hfac (le_of_lt hb2_sq)
    exact_mod_cast this
  have h3N : 3 * a₁ ^ 2 < N := lt_of_lt_of_le h3a hb2N
  have ha1_6 : N ^ 4 < a₁ ^ 6 := by
    have h1 : (N ^ 2) ^ 2 < (a₁ ^ 3) ^ 2 := Nat.pow_lt_pow_left ha1N (by decide)
    simpa only [← pow_mul] using h1
  have hN3 : (3 * a₁ ^ 2) ^ 3 < N ^ 3 := Nat.pow_lt_pow_left h3N (by decide)
  have hN4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by decide)
  have heq6 : (3 * a₁ ^ 2) ^ 3 = 27 * a₁ ^ 6 := by ring
  omega

private lemma card_PC_le (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p =>
        p.1 ≤ p.2 ∧ p.1 ^ 3 + 1 ∣ p.2 ^ 3 + 1).filter
      fun p => p.1 < p.2 ∧ N ^ 2 < p.1 ^ 3).card ≤ 2 * N := by
  let P := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 ≤ p.2 ∧ p.1 ^ 3 + 1 ∣ p.2 ^ 3 + 1
  let PC := P.filter fun p => p.1 < p.2 ∧ N ^ 2 < p.1 ^ 3
  show PC.card ≤ 2 * N
  have hle : PC.card ≤ (range (N + 1)).card := by
    refine card_le_card_of_injOn (fun p => (p.2 ^ 3 + 1) / (p.1 ^ 3 + 1)) ?_ ?_
    · intro p hp
      simp only [PC, P, mem_coe, mem_filter, mem_product, mem_Icc,
          mem_range] at hp ⊢
      have hm3 : p.2 ^ 3 + 1 ≤ N ^ 3 + 1 := by
        have := Nat.pow_le_pow_left hp.1.1.2.2 3; omega
      have hk3 : N ^ 2 + 1 ≤ p.1 ^ 3 + 1 := by omega
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hstep : N ^ 3 + 1 < (N + 1) * (N ^ 2 + 1) := by nlinarith
      have hmul : (N + 1) * (N ^ 2 + 1) ≤ (N + 1) * (p.1 ^ 3 + 1) :=
        Nat.mul_le_mul_left (N + 1) hk3
      omega
    · intro p₁ h₁ p₂ h₂ heq
      simp only [PC, P, mem_coe, mem_filter, mem_product, mem_Icc] at h₁ h₂
      set q := (p₁.2 ^ 3 + 1) / (p₁.1 ^ 3 + 1)
      have hq1 : q * (p₁.1 ^ 3 + 1) = p₁.2 ^ 3 + 1 := Nat.div_mul_cancel h₁.1.2.2
      have hq2 : q * (p₂.1 ^ 3 + 1) = p₂.2 ^ 3 + 1 := by
        dsimp only at heq
        rw [show q = (p₂.2 ^ 3 + 1) / (p₂.1 ^ 3 + 1) from heq]
        exact Nat.div_mul_cancel h₂.1.2.2
      have hq_ge2 : 2 ≤ q := by
        have hlt : p₁.1 ^ 3 + 1 < p₁.2 ^ 3 + 1 := by
          have := Nat.pow_lt_pow_left h₁.2.1 (by decide : 3 ≠ 0); omega
        nlinarith
      have hk_eq : p₁.1 = p₂.1 := by
        rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq' | hgt
        · exact False.elim (pc_quotient_step hN hq_ge2 h₂.1.1.2.1 h₂.1.1.2.2 h₁.2.2 hlt hq1 hq2)
        · exact heq'
        · exact False.elim (pc_quotient_step hN hq_ge2 h₁.1.1.2.1 h₁.1.1.2.2 h₂.2.2 hgt hq2 hq1)
      have hm_eq : p₁.2 = p₂.2 := by
        have h3 : p₁.2 ^ 3 = p₂.2 ^ 3 := by rw [hk_eq] at hq1; omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0); omega
        · have := Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0); omega
      exact Prod.ext hk_eq hm_eq
  rw [card_range] at hle
  omega

private lemma exists_sum_a_bound :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → (∑ m ∈ Finset.Icc 1 N, (a m : ℝ)) ≤ K * (N : ℝ) := by
  obtain ⟨C4, hC4⟩ := exists_rho_pow_bound 4 (by decide)
  obtain ⟨C6, hC6⟩ := exists_rho_pow_bound 6 (by decide)
  refine ⟨((3 + 6 * C4 + 4 * C6 : ℕ) : ℝ), fun N hN => ?_⟩
  -- Express `∑_{m=1}^N a(m)` as the cardinality of `P = {(k, m) ∈ Icc 1 N × Icc 1 N | k ≤ m ∧ k^3+1 ∣ m^3+1}`
  let P := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 ≤ p.2 ∧ p.1 ^ 3 + 1 ∣ p.2 ^ 3 + 1
  have hsum_eq : ∑ m ∈ Finset.Icc 1 N, a m = P.card := by
    have hfib : P.card = ∑ m ∈ Finset.Icc 1 N, (P.filter fun p => p.2 = m).card := by
      refine card_eq_sum_card_fiberwise fun p hp => ?_
      exact (mem_product.mp (mem_filter.mp hp).1).2
    rw [hfib]
    refine sum_congr rfl fun m hm => ?_
    unfold a
    apply card_bij (fun k _ => (k, m))
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk hm
      simp only [P, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨hk.1.1, le_trans hk.1.2 hm.2⟩, hm⟩, hk.1.2, hk.2⟩, trivial⟩
    · intro k₁ _ k₂ _ heq; exact congrArg Prod.fst heq
    · intro p hp
      simp only [P, mem_filter, mem_product, mem_Icc] at hp
      refine ⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.1.1.1, hp.2 ▸ hp.1.2.1⟩,
        hp.2 ▸ hp.1.2.2⟩, Prod.ext rfl hp.2.symm⟩
  -- Split `P` into diagonal `P0` (`k = m`), `PA` (`k < m ∧ k^3 ≤ N`), `PB` (`k < m ∧ N < k^3 ∧ k^3 ≤ N^2`), `PC` (`k < m ∧ N^2 < k^3`)
  let P0 := P.filter fun p => p.1 = p.2
  let PA := P.filter fun p => p.1 < p.2 ∧ p.1 ^ 3 ≤ N
  let PB := P.filter fun p => p.1 < p.2 ∧ N < p.1 ^ 3 ∧ p.1 ^ 3 ≤ N ^ 2
  let PC := P.filter fun p => p.1 < p.2 ∧ N ^ 2 < p.1 ^ 3
  have hcover : P ⊆ P0 ∪ PA ∪ PB ∪ PC := by
    intro p hp
    have hle : p.1 ≤ p.2 := (mem_filter.mp hp).2.1
    simp only [mem_union, P0, PA, PB, PC, mem_filter]
    by_cases heq : p.1 = p.2
    · exact Or.inl (Or.inl (Or.inl ⟨hp, heq⟩))
    · have hlt : p.1 < p.2 := by omega
      by_cases h1 : p.1 ^ 3 ≤ N
      · exact Or.inl (Or.inl (Or.inr ⟨hp, hlt, h1⟩))
      · by_cases h2 : p.1 ^ 3 ≤ N ^ 2
        · exact Or.inl (Or.inr ⟨hp, hlt, by omega, h2⟩)
        · exact Or.inr ⟨hp, hlt, by omega⟩
  have hP_le : P.card ≤ P0.card + PA.card + PB.card + PC.card := by
    calc P.card ≤ (P0 ∪ PA ∪ PB ∪ PC).card := card_le_card hcover
      _ ≤ (P0 ∪ PA ∪ PB).card + PC.card := card_union_le _ _
      _ ≤ (P0 ∪ PA).card + PB.card + PC.card := by have := card_union_le (P0 ∪ PA) PB; omega
      _ ≤ P0.card + PA.card + PB.card + PC.card := by have := card_union_le P0 PA; omega
  -- Bound `P0.card ≤ N`
  have hP0 : P0.card ≤ N := by
    have hle : P0.card ≤ (Finset.Icc 1 N).card := by
      refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
      · exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      · have e1 : p₁.1 = p₁.2 := (mem_filter.mp h₁).2
        have e2 : p₂.1 = p₂.2 := (mem_filter.mp h₂).2
        exact Prod.ext heq (by omega)
    simpa [Nat.card_Icc] using hle
  -- Bound `PA.card`: `(PA.card : ℝ) ≤ ((6 * C4 : ℕ) : ℝ) * N`
  have hPA : (PA.card : ℝ) ≤ ((6 * C4 : ℕ) : ℝ) * (N : ℝ) := by
    have hrho4 : ∀ k : ℕ, 1 ≤ k → rho (k ^ 3 + 1) ≤ 2 * C4 * k := by
      intro k hk
      have h4 := hC4 (k ^ 3 + 1) (by omega)
      have hpow_le : C4 ^ 4 * (k ^ 3 + 1) ≤ (2 * C4 * k) ^ 4 := by
        have h3 : k ^ 3 + 1 ≤ 16 * k ^ 4 := by
          have hk3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right hk (by decide)
          have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k hk
          omega
        calc C4 ^ 4 * (k ^ 3 + 1)
            ≤ C4 ^ 4 * (16 * k ^ 4) := Nat.mul_le_mul_left _ h3
          _ = (2 * C4 * k) ^ 4 := by ring
      have hpow := h4.trans hpow_le
      by_contra hgt
      have hlt : 2 * C4 * k < rho (k ^ 3 + 1) := by omega
      have : (2 * C4 * k) ^ 4 < rho (k ^ 3 + 1) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
      omega
    let K_A := (Finset.Icc 1 N).filter fun k => k ^ 3 ≤ N
    have hPA_sum : PA.card ≤ ∑ k ∈ K_A, (N / (k ^ 3 + 1) + 1) * rho (k ^ 3 + 1) := by
      have hfib : PA.card = ∑ k ∈ K_A, (PA.filter fun p => p.1 = k).card := by
        refine card_eq_sum_card_fiberwise fun p hp => ?_
        have hp' := mem_filter.mp hp
        have hpP := mem_filter.mp hp'.1
        have hpProd := mem_product.mp hpP.1
        exact mem_filter.mpr ⟨hpProd.1, hp'.2.2⟩
      rw [hfib]
      refine sum_le_sum fun k hk => ?_
      calc (PA.filter fun p => p.1 = k).card
          ≤ ((Finset.Icc 1 N).filter fun m => k ^ 3 + 1 ∣ m ^ 3 + 1).card := by
            refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
            · have hp1 := mem_filter.mp (mem_coe.mp hp)
              have hp2 := mem_filter.mp hp1.1
              have hp3 := mem_filter.mp hp2.1
              have hp4 := mem_product.mp hp3.1
              exact mem_coe.mpr (mem_filter.mpr ⟨hp4.2, hp1.2 ▸ hp3.2.2⟩)
            · have e1 : p₁.1 = k := (mem_filter.mp (mem_coe.mp h₁)).2
              have e2 : p₂.1 = k := (mem_filter.mp (mem_coe.mp h₂)).2
              exact Prod.ext (by omega) heq
        _ ≤ (N / (k ^ 3 + 1) + 1) * rho (k ^ 3 + 1) := count_sols_le_period (by omega)
    have hPA_real : (PA.card : ℝ) ≤
        ∑ k ∈ K_A, (2 * (C4 : ℝ)) * ((N : ℝ) / ((k : ℝ) ^ 2) + (k : ℝ)) := by
      calc (PA.card : ℝ)
          ≤ ∑ k ∈ K_A, (((N / (k ^ 3 + 1) + 1) * rho (k ^ 3 + 1) : ℕ) : ℝ) := by exact_mod_cast hPA_sum
        _ ≤ ∑ k ∈ K_A, (2 * (C4 : ℝ)) * ((N : ℝ) / ((k : ℝ) ^ 2) + (k : ℝ)) := by
            refine sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
            have hdiv : ((N / (k ^ 3 + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((k : ℝ) ^ 3) := by
              have h1 : (N / (k ^ 3 + 1)) * (k ^ 3 + 1) ≤ N := Nat.div_mul_le_self N (k ^ 3 + 1)
              have h1r : ((N / (k ^ 3 + 1) : ℕ) : ℝ) * (((k : ℝ) ^ 3) + 1) ≤ (N : ℝ) := by exact_mod_cast h1
              rw [le_div_iff₀ (pow_pos hkpos 3)]
              nlinarith [Nat.cast_nonneg (α := ℝ) (N / (k ^ 3 + 1))]
            have hrho_r : (rho (k ^ 3 + 1) : ℝ) ≤ 2 * (C4 : ℝ) * (k : ℝ) := by exact_mod_cast hrho4 k hk1
            push_cast
            have hstep : ((N / (k ^ 3 + 1) : ℕ) : ℝ) + 1 ≤ (N : ℝ) / ((k : ℝ) ^ 3) + 1 := by linarith
            calc (((N / (k ^ 3 + 1) : ℕ) : ℝ) + 1) * (rho (k ^ 3 + 1) : ℝ)
                ≤ ((N : ℝ) / ((k : ℝ) ^ 3) + 1) * (2 * (C4 : ℝ) * (k : ℝ)) :=
                  mul_le_mul hstep hrho_r (Nat.cast_nonneg _) (by positivity)
              _ = 2 * (C4 : ℝ) * ((N : ℝ) / ((k : ℝ) ^ 2) + (k : ℝ)) := by
                  field_simp [ne_of_gt hkpos]
    have hsum1 : ∑ k ∈ K_A, (N : ℝ) / ((k : ℝ) ^ 2) ≤ 2 * (N : ℝ) := by
      have hsub : K_A ⊆ Finset.Icc 1 N := filter_subset _ _
      calc ∑ k ∈ K_A, (N : ℝ) / ((k : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 1 N, (N : ℝ) / ((k : ℝ) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
        _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le N) (Nat.cast_nonneg N)
        _ = 2 * (N : ℝ) := by ring
    have hsum2 : ∑ k ∈ K_A, (k : ℝ) ≤ (N : ℝ) := by
      have hnat : ∑ k ∈ K_A, k ≤ N := by
        by_cases hemp : K_A = ∅
        · rw [hemp]; simp
        · let M := K_A.max' (nonempty_iff_ne_empty.mpr hemp)
          have hM_mem : M ∈ K_A := max'_mem _ _
          have hM3 : M ^ 3 ≤ N := (mem_filter.mp hM_mem).2
          have hM1 : 1 ≤ M := (mem_Icc.mp (mem_filter.mp hM_mem).1).1
          have hsub : K_A ⊆ Finset.Icc 1 M := fun k hk =>
            mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, le_max' K_A k hk⟩
          calc ∑ k ∈ K_A, k ≤ ∑ k ∈ K_A, M := sum_le_sum fun k hk => le_max' K_A k hk
            _ = K_A.card * M := by rw [sum_const, smul_eq_mul]
            _ ≤ (Finset.Icc 1 M).card * M := Nat.mul_le_mul_right M (card_le_card hsub)
            _ = M * M := by simp [Nat.card_Icc]
            _ ≤ M ^ 3 := by nlinarith
            _ ≤ N := hM3
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hPA_fin : ∑ k ∈ K_A, (2 * (C4 : ℝ)) * ((N : ℝ) / ((k : ℝ) ^ 2) + (k : ℝ)) ≤
        6 * (C4 : ℝ) * (N : ℝ) := by
      rw [← mul_sum, sum_add_distrib]
      nlinarith [Nat.cast_nonneg (α := ℝ) C4]
    have hC4eq : ((6 * C4 : ℕ) : ℝ) = 6 * (C4 : ℝ) := by push_cast; ring
    rw [hC4eq]
    linarith
  -- Bound `PB.card ≤ 4 * C6 * N`
  have hPB : PB.card ≤ 4 * C6 * N := by
    have hrho6 : ∀ k : ℕ, 1 ≤ k → rho (k ^ 3 + 1) ≤ 2 * C6 * (Nat.sqrt k + 1) := by
      intro k hk
      have h6 := hC6 (k ^ 3 + 1) (by omega)
      have hk_sq : k < (Nat.sqrt k + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt k; nlinarith
      have hk3_le : k ^ 3 ≤ (Nat.sqrt k + 1) ^ 6 := by
        calc k ^ 3 ≤ ((Nat.sqrt k + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left (le_of_lt hk_sq) 3
          _ = (Nat.sqrt k + 1) ^ 6 := by ring
      have hpow_le : C6 ^ 6 * (k ^ 3 + 1) ≤ (2 * C6 * (Nat.sqrt k + 1)) ^ 6 := by
        have h3 : k ^ 3 + 1 ≤ 64 * (Nat.sqrt k + 1) ^ 6 := by
          have hpos : 1 ≤ (Nat.sqrt k + 1) ^ 6 := Nat.one_le_pow 6 _ (by omega)
          omega
        calc C6 ^ 6 * (k ^ 3 + 1)
            ≤ C6 ^ 6 * (64 * (Nat.sqrt k + 1) ^ 6) := Nat.mul_le_mul_left _ h3
          _ = (2 * C6 * (Nat.sqrt k + 1)) ^ 6 := by ring
      have hpow := h6.trans hpow_le
      by_contra hgt
      have hlt : 2 * C6 * (Nat.sqrt k + 1) < rho (k ^ 3 + 1) := by omega
      have : (2 * C6 * (Nat.sqrt k + 1)) ^ 6 < rho (k ^ 3 + 1) ^ 6 := Nat.pow_lt_pow_left hlt (by decide)
      omega
    let K_B := (Finset.Icc 1 N).filter fun k => N < k ^ 3 ∧ k ^ 3 ≤ N ^ 2
    have hPB_sum : PB.card ≤ ∑ k ∈ K_B, rho (k ^ 3 + 1) := by
      have hfib : PB.card = ∑ k ∈ K_B, (PB.filter fun p => p.1 = k).card := by
        refine card_eq_sum_card_fiberwise fun p hp => ?_
        have hp' := mem_filter.mp hp
        have hpP := mem_filter.mp hp'.1
        have hpProd := mem_product.mp hpP.1
        exact mem_filter.mpr ⟨hpProd.1, hp'.2.2⟩
      rw [hfib]
      refine sum_le_sum fun k hk => ?_
      have hkN : N < k ^ 3 := (mem_filter.mp hk).2.1
      unfold rho
      refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
      · have hp1 := mem_filter.mp (mem_coe.mp hp)
        have hp2 := mem_filter.mp hp1.1
        have hp3 := mem_filter.mp hp2.1
        have hp4 := mem_product.mp hp3.1
        have hmN : p.2 ≤ N := (mem_Icc.mp hp4.2).2
        exact mem_coe.mpr (mem_filter.mpr
          ⟨mem_range.mpr (by omega), hp1.2 ▸ hp3.2.2⟩)
      · have e1 : p₁.1 = k := (mem_filter.mp (mem_coe.mp h₁)).2
        have e2 : p₂.1 = k := (mem_filter.mp (mem_coe.mp h₂)).2
        exact Prod.ext (by omega) heq
    by_cases hemp : K_B = ∅
    · rw [hemp, sum_empty] at hPB_sum; omega
    · let M := K_B.max' (nonempty_iff_ne_empty.mpr hemp)
      have hM_mem : M ∈ K_B := max'_mem _ _
      have hM_leN : M ≤ N := (mem_Icc.mp (mem_filter.mp hM_mem).1).2
      have hM3 : M ^ 3 ≤ N ^ 2 := (mem_filter.mp hM_mem).2.2
      have hsub : K_B ⊆ Finset.Icc 1 M := fun k hk =>
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, le_max' K_B k hk⟩
      have hMsq : M * Nat.sqrt M ≤ N := by
        have hsq : (M * Nat.sqrt M) ^ 2 ≤ N ^ 2 := by
          have h1 : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
          calc (M * Nat.sqrt M) ^ 2 = M ^ 2 * (Nat.sqrt M * Nat.sqrt M) := by ring
            _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ h1
            _ = M ^ 3 := by ring
            _ ≤ N ^ 2 := hM3
        nlinarith
      calc PB.card ≤ ∑ k ∈ K_B, rho (k ^ 3 + 1) := hPB_sum
        _ ≤ ∑ k ∈ K_B, 2 * C6 * (Nat.sqrt M + 1) := by
            refine sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
            have hkM : k ≤ M := le_max' K_B k hk
            exact (hrho6 k hk1).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt hkM) 1))
        _ = K_B.card * (2 * C6 * (Nat.sqrt M + 1)) := by rw [sum_const, smul_eq_mul]
        _ ≤ (Finset.Icc 1 M).card * (2 * C6 * (Nat.sqrt M + 1)) :=
            Nat.mul_le_mul_right _ (card_le_card hsub)
        _ = 2 * C6 * (M * Nat.sqrt M + M) := by simp [Nat.card_Icc]; ring
        _ ≤ 2 * C6 * (N + N) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * C6 * N := by ring
  -- Bound `PC.card ≤ 2 * N` via injectivity of `q = (m^3 + 1) / (k^3 + 1)`
  have hPC : PC.card ≤ 2 * N := card_PC_le N hN
  -- Combine all four pieces
  have hsum_real : (∑ m ∈ Finset.Icc 1 N, (a m : ℝ)) = (P.card : ℝ) := by exact_mod_cast hsum_eq
  have hP_real : (P.card : ℝ) ≤ (P0.card : ℝ) + (PA.card : ℝ) + (PB.card : ℝ) + (PC.card : ℝ) := by
    exact_mod_cast hP_le
  have hP0_r : (P0.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hP0
  have hPB_r : (PB.card : ℝ) ≤ ((4 * C6 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hPB
  have hPC_r : (PC.card : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hPC
  rw [hsum_real]
  push_cast at hPA hPB_r ⊢
  linarith

/-! ## Step 3: Disproof of `main` -/

private theorem main_disproof : ¬ (∃ C : ℝ, 1 < C ∧ C < 3 / 2 ∧
    Filter.Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / n) / Real.log (Real.log n))
      Filter.atTop (nhds C)) := by
  rintro ⟨C, hC1, _, hlim⟩
  obtain ⟨K, hK⟩ := exists_sum_a_bound
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / (n : ℝ)) / Real.log (Real.log (n : ℝ)))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ => K / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hloglog_top
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hloglog_top.eventually_gt_atTop 0] with n hll
      have hnum : (0 : ℝ) ≤ (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / (n : ℝ) :=
        div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact div_nonneg hnum (le_of_lt hll)
    · filter_upwards [Filter.eventually_ge_atTop 1, hloglog_top.eventually_gt_atTop 0] with n hn hll
      apply div_le_div_of_nonneg_right _ (le_of_lt hll)
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hnpos]
      exact hK n hn
  have hC0 : C = 0 := tendsto_nhds_unique hlim hzero
  linarith

end OMA.S_oeis_a069929

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069929.main) :=
  OMA.S_oeis_a069929.main_disproof
