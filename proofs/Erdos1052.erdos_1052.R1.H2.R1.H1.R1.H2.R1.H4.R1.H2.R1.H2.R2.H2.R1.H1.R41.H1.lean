import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41

-- Copied from the accepted proof of step Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H1.

namespace OMA.Desk6Frei


theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]


theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]


theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs



def B (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (1 + 1 / ((6 * j + 7 : ℕ) : ℚ))

theorem B_nonneg (k : ℕ) : 0 ≤ B k :=
  Finset.prod_nonneg fun j _ => by positivity

theorem B_succ (k : ℕ) : B (k + 1) = B k * (1 + 1 / ((6 * k + 7 : ℕ) : ℚ)) := by
  unfold B
  rw [Finset.prod_range_succ]

theorem B_mono {k m : ℕ} (h : k ≤ m) : B k ≤ B m := by
  induction m, h using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih =>
    rw [B_succ]
    have h1 : (1 : ℚ) ≤ 1 + 1 / ((6 * m + 7 : ℕ) : ℚ) := by
      have : (0 : ℚ) ≤ 1 / ((6 * m + 7 : ℕ) : ℚ) := by positivity
      linarith
    calc B k ≤ B m := ih
      _ = B m * 1 := (mul_one _).symm
      _ ≤ B m * (1 + 1 / ((6 * m + 7 : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left h1 (B_nonneg m)

theorem card_lt_of_lt {s : Finset ℕ} {a : ℕ} (ha : a % 6 = 1 ∧ 7 ≤ a)
    (hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q) (hlt : ∀ q ∈ s, q < a) : 6 * s.card + 7 ≤ a := by
  have hinj : Set.InjOn (fun q => (q - 7) / 6) (s : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := hs x hx
    have hy' := hs y hy
    simp only at hxy
    omega
  have hsub : s.image (fun q => (q - 7) / 6) ⊆ Finset.range ((a - 7) / 6) := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨q, hq, rfl⟩ := hj
    have hq' := hs q hq
    have hqa := hlt q hq
    rw [Finset.mem_range]
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
  omega

theorem prod_le_B (s : Finset ℕ) (hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q) :
    ∏ q ∈ s, (1 + 1 / (q : ℚ)) ≤ B s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [B]
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcard := card_lt_of_lt ha hs' hlt
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, B_succ]
    have h1 : 1 + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < ((6 * s.card + 7 : ℕ) : ℚ) := by positivity
      have hle : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast hcard
      have := one_div_le_one_div_of_le hpos hle
      linarith
    have h0 : (0 : ℚ) ≤ ∏ q ∈ s, (1 + 1 / (q : ℚ)) := Finset.prod_nonneg fun q _ => by positivity
    have h2 : (0 : ℚ) ≤ 1 + 1 / (a : ℚ) := by positivity
    calc (1 + 1 / (a : ℚ)) * ∏ q ∈ s, (1 + 1 / (q : ℚ))
        ≤ (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) * B s.card :=
          mul_le_mul h1 (ih hs') h0 (by positivity)
      _ = B s.card * (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) := mul_comm _ _

theorem B_one : B 1 < 2 := by
  simp only [B, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

theorem B_nine : 5 / 4 * B 9 < 2 := by
  simp only [B, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

theorem B_fortynine : (1 + 1 / 1024) * B 49 < 2 := by
  simp only [B, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num



theorem frei {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := fun p hp =>
    hprod ▸ Finset.dvd_prod_of_mem _ hp
  have h3' : ∀ m : ℕ, 3 ∣ m → m ∣ 2 * n → False := fun m hm hmn =>
    h3 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 3 2)).mp (hm.trans hmn))
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
    intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 (Nat.dvd_of_mem_primeFactors hp)
    have hc : ¬ 3 ∣ p ^ n.factorization p := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
        (Nat.prime_three.dvd_of_dvd_pow h)).symm
    have h1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h => h3' _ h (hdvd p hp)
    omega
  have heven : Even (padicValNat 2 n) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have ha : 0 < padicValNat 2 n := hodd.pos
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
    have hd := hdvd 2 h2mem
    rw [hf2] at hd
    obtain ⟨d, hd'⟩ := hodd
    apply h3' _ _ hd
    rw [hd', pow_succ, pow_mul]
    have h4 : (2 ^ 2) ^ d % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  refine ⟨heven, ?_, hres⟩
  by_contra hlt
  set O := n.primeFactors.erase 2 with hO_def
  have hOmem : ∀ p ∈ O, p ∈ n.primeFactors ∧ p ≠ 2 := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  have hepos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have hodd : ∀ p ∈ O, p ^ n.factorization p % 2 = 1 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hOmem p hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    exact Nat.odd_iff.mp hpo.pow
  have hval : ∀ p ∈ O, p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hOmem p hp
    have h1 := hres p hp1 hp2
    have h2 := hodd p hp
    have hpp := Nat.prime_of_mem_primeFactors hp1
    have h4 : 2 ≤ p ^ n.factorization p :=
      le_trans hpp.two_le (Nat.le_self_pow (by have := hepos p hp1; omega) p)
    omega
  have hcount : O.card ≤ padicValNat 2 n + 1 := by
    have h1 : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
        Nat.dvd_of_mod_eq_zero (by have := hodd p hp; omega)
    have h2 : ∏ p ∈ O, (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
    have h4 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (h1.trans h2)
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2] at h4
    omega
  have hq : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have hn' : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      have := Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at this
    have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    rw [Finset.prod_congr rfl fun p hp => one_add_div (hne p hp), Finset.prod_div_distrib]
    have hcast : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p + 1)) = 2 * (n : ℚ) := by
      have := congrArg (Nat.cast : ℕ → ℚ) hprod
      push_cast at this
      rw [← this]
      exact Finset.prod_congr rfl fun p _ => add_comm _ _
    have hcast2 : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
      have := congrArg (Nat.cast : ℕ → ℚ) hn'
      push_cast at this
      exact this
    rw [hcast, hcast2]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  have hOprod : ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) ≤ B O.card := by
    have hinj : Set.InjOn (fun p => p ^ n.factorization p) (O : Set ℕ) := by
      intro x hx y hy hxy
      obtain ⟨hx1, -⟩ := hOmem x hx
      obtain ⟨hy1, -⟩ := hOmem y hy
      have hxp := Nat.prime_of_mem_primeFactors hx1
      have hyp := Nat.prime_of_mem_primeFactors hy1
      have hex := hepos x hx1
      simp only at hxy
      have hxd : x ∣ y ^ n.factorization y := hxy ▸ dvd_pow_self x (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hxp hyp).mp (hxp.dvd_of_dvd_pow hxd)
    have := prod_le_B (O.image fun p => p ^ n.factorization p) (by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact hval p hp)
    rw [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at this
    push_cast at this
    exact this
  have hP0 : 0 ≤ ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) :=
    Finset.prod_nonneg fun p _ => by positivity
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, ← hO_def, hf2] at hq
    simp only [Nat.cast_ofNat] at hq
    have ha1 : 1 ≤ padicValNat 2 n := by
      rw [← hf2]
      exact hepos 2 h2
    obtain ⟨d, hd⟩ := heven
    by_cases hsmall : padicValNat 2 n ≤ 8
    · have hk : O.card ≤ 9 := by omega
      have h54 : (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) ≤ 5 / 4 := by
        have h4 : (4 : ℚ) ≤ 2 ^ padicValNat 2 n := by
          have : (4 : ℕ) ≤ 2 ^ padicValNat 2 n :=
            calc (4 : ℕ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have := one_div_le_one_div_of_le (by norm_num) h4
        linarith
      have := mul_le_mul h54 (hOprod.trans (B_mono hk)) hP0 (by norm_num)
      linarith [B_nine]
    · have hk : O.card ≤ 49 := by omega
      have h1024 : (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) ≤ 1 + 1 / 1024 := by
        have h4 : (1024 : ℚ) ≤ 2 ^ padicValNat 2 n := by
          have : (1024 : ℕ) ≤ 2 ^ padicValNat 2 n :=
            calc (1024 : ℕ) = 2 ^ 10 := by norm_num
              _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have := one_div_le_one_div_of_le (by norm_num) h4
        linarith
      have := mul_le_mul h1024 (hOprod.trans (B_mono hk)) hP0 (by norm_num)
      linarith [B_fortynine]
  · have hOeq : O = n.primeFactors := Finset.erase_eq_of_notMem h2
    have ha0 : padicValNat 2 n = 0 := by
      rw [← hf2]
      exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    have hk : O.card ≤ 1 := by omega
    rw [← hOeq] at hq
    have := hOprod.trans (B_mono hk)
    linarith [B_one]

end OMA.Desk6Frei

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H1 := by
  intro n hn h3
  exact OMA.Desk6Frei.frei hn h3
