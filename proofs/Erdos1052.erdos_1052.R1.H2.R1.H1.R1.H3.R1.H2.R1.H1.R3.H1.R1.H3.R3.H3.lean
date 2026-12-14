import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R3

theorem L1 : ∀ (n : ℕ), 0 < n → insert n (Erdos1052.properUnitaryDivisors n) = n.divisors.filter (fun d => d.Coprime (n / d)) := by
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  ext d
  simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors,
    Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro (rfl | ⟨_, hd, hc⟩)
    · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn]⟩
    · exact ⟨⟨hd, hn0⟩, hc⟩
  · rintro ⟨⟨hd, _⟩, hc⟩
    by_cases h : d = n
    · exact Or.inl h
    · have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd) h
      exact Or.inr ⟨⟨Nat.succ_le_of_lt hdpos, hdlt⟩, hd, hc⟩

theorem L2 : ∀ (n d : ℕ), n ≠ 0 → d ∣ n → d.Coprime (n / d) → (∏ p ∈ d.primeFactors, p ^ n.factorization p) = d := by
  intro n d hn hdn hc
  have hm : d * (n / d) = n := by
    calc
      d * (n / d) = (n / d) * d := Nat.mul_comm _ _
      _ = n := Nat.div_mul_cancel hdn
  have hd : d ≠ 0 := by
    intro h
    apply hn
    simpa only [h, zero_mul] using hm.symm
  have hq : n / d ≠ 0 := by
    intro h
    apply hn
    simpa only [h, mul_zero] using hm.symm
  have hf : n.factorization = d.factorization + (n / d).factorization := by
    calc
      n.factorization = (d * (n / d)).factorization :=
        congrArg Nat.factorization hm.symm
      _ = d.factorization + (n / d).factorization :=
        Nat.factorization_mul hd hq
  calc
    (∏ p ∈ d.primeFactors, p ^ n.factorization p) =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpp : p.Prime := by
        first
        | exact Nat.prime_of_mem_primeFactors hp
        | exact (Nat.mem_primeFactors.mp hp).1
      have hpd : p ∣ d := by
        first
        | exact Nat.dvd_of_mem_primeFactors hp
        | exact (Nat.mem_primeFactors.mp hp).2.1
      have hpq : ¬ p ∣ n / d := by
        intro h
        have hg : d.gcd (n / d) = 1 := hc
        have h1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hpd h
        exact hpp.ne_one (by simpa using h1)
      have hz : (n / d).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpq
      have he : n.factorization p = d.factorization p := by
        rw [hf, Finsupp.add_apply, hz, add_zero]
      rw [he]
    _ = d := by
      first
      | exact Nat.prod_factorization_pow_eq_self hd
      | have hrec : d.factorization.prod (fun p k => p ^ k) = d := by
          first
          | exact Nat.prod_factorization_pow_eq_self hd
          | exact?
        have hs : d.factorization.support = d.primeFactors := by
          first
          | exact Nat.support_factorization d
          | rfl
          | exact?
        simpa only [Finsupp.prod, hs] using hrec

theorem L3 : ∀ (n : ℕ) (s : Finset ℕ), n ≠ 0 → s ⊆ n.primeFactors → (∏ q ∈ s, q ^ n.factorization q).primeFactors = s := by
  intro n s hn hs
  have hmem : ∀ q ∈ s, q.Prime ∧ q ∣ n := by
    intro q hq
    have h := hs hq
    rw [Nat.mem_primeFactors] at h
    tauto
  have hprod : (∏ q ∈ s, q ^ n.factorization q) ≠ 0 := by
    exact ne_of_gt (Finset.prod_pos fun q hq => pow_pos (hmem q hq).1.pos _)
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · intro h
    have hp : p.Prime := by tauto
    have hd : p ∣ ∏ q ∈ s, q ^ n.factorization q := by tauto
    have hp' : Prime p := by
      first | exact hp.prime | exact Nat.prime_iff.mp hp | exact?
    have hex : ∃ q ∈ s, p ∣ q ^ n.factorization q := by
      first
      | exact hp'.dvd_finsetProd_iff.mp hd
      | exact (hp'.dvd_finsetProd_iff _).mp hd
      | exact (hp'.dvd_finsetProd_iff _ _).mp hd
      | simpa only [hp'.dvd_finsetProd_iff] using hd
    obtain ⟨q, hqs, hdq⟩ := hex
    have hdq' : p ∣ q := by
      first | exact hp.dvd_of_dvd_pow hdq | exact hp'.dvd_of_dvd_pow hdq | exact?
    have hq := (hmem q hqs).1
    have heq : p = q := by
      first
      | exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hdq'
      | exact ((Nat.dvd_prime hq).mp hdq').resolve_left hp.ne_one
      | exact?
    rwa [heq]
  · intro hps
    obtain ⟨hp, hpn⟩ := hmem p hps
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have he : 0 < n.factorization p := by
      apply hp.factorization_pos_of_dvd <;> assumption
    have hd₁ : p ∣ p ^ n.factorization p := by
      first
      | exact dvd_pow_self p (ne_of_gt he)
      | exact dvd_pow_self p he
      | have hk : n.factorization p = (n.factorization p - 1) + 1 := by omega
        exact ⟨p ^ (n.factorization p - 1), by conv_lhs => rw [hk, pow_succ']⟩
    have hd₂ : p ^ n.factorization p ∣ ∏ q ∈ s, q ^ n.factorization q :=
      Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hps
    have hd := hd₁.trans hd₂
    tauto

theorem L4 : ∀ (n : ℕ) (s : Finset ℕ), n ≠ 0 → s ⊆ n.primeFactors → (∏ q ∈ s, q ^ n.factorization q) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  intro n s hn hs
  let d := ∏ q ∈ s, q ^ n.factorization q
  let e := ∏ q ∈ n.primeFactors \ s, q ^ n.factorization q
  have hall : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n := by
    refine L2 n n hn (by simp) ?_
    simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
  have hmul : d * e = n := by
    calc
      d * e = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
        dsimp only [d, e]
        first
        | rw [Finset.prod_sdiff hs]
        | rw [mul_comm, Finset.prod_sdiff hs]
      _ = n := hall
  have hdvd : d ∣ n := ⟨e, hmul.symm⟩
  have hd : d ≠ 0 := by
    intro h
    exact hn (by simpa only [h, zero_mul] using hmul.symm)
  have he : e ≠ 0 := by
    intro h
    exact hn (by simpa only [h, mul_zero] using hmul.symm)
  have hquot : n / d = e := by
    apply mul_right_cancel₀ hd
    exact (Nat.div_mul_cancel hdvd).trans (hmul.symm.trans (Nat.mul_comm d e))
  have ht : n.primeFactors \ s ⊆ n.primeFactors := by
    intro p hp
    exact (Finset.mem_sdiff.mp hp).1
  have hds : d.primeFactors = s := L3 n s hn hs
  have het : e.primeFactors = n.primeFactors \ s := L3 n _ hn ht
  have hcop : d.Coprime e := by
    change Nat.gcd d e = 1
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left d e)
    have hpe : p ∣ e := hpg.trans (Nat.gcd_dvd_right d e)
    have hmd : p ∈ d.primeFactors := by
      simp [Nat.mem_primeFactors, hp, hpd, hd]
    have hme : p ∈ e.primeFactors := by
      simp [Nat.mem_primeFactors, hp, hpe, he]
    rw [hds] at hmd
    rw [het] at hme
    exact (Finset.mem_sdiff.mp hme).2 hmd
  change d ∈ n.divisors.filter (fun a => a.Coprime (n / a))
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, ?_⟩
  change d.Coprime (n / d)
  rw [hquot]
  exact hcop

theorem L5 : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∑ t ∈ s.powerset, ∏ p ∈ t, f p) = ∏ p ∈ s, (1 + f p) := by
  intro s f
  calc
    (∑ t ∈ s.powerset, ∏ p ∈ t, f p) = ∏ p ∈ s, (f p + 1) := by
      rw [Finset.prod_add] <;> simp
    _ = ∏ p ∈ s, (1 + f p) := by
      apply Finset.prod_congr rfl
      intro p _
      exact Nat.add_comm (f p) 1

theorem L6 : ∀ (n : ℕ), n ≠ 0 → (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d) = ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
  intro n hn
  rw [← L5 n.primeFactors (fun q => q ^ n.factorization q)]
  symm
  refine Finset.sum_bij (fun s _ => ∏ q ∈ s, q ^ n.factorization q) ?_ ?_ ?_ ?_
  · intro s hs
    exact L4 n s hn (Finset.mem_powerset.mp hs)
  · intro s hs t ht h
    calc
      s = (∏ q ∈ s, q ^ n.factorization q).primeFactors :=
        (L3 n s hn (Finset.mem_powerset.mp hs)).symm
      _ = (∏ q ∈ t, q ^ n.factorization q).primeFactors :=
        congrArg Nat.primeFactors h
      _ = t := L3 n t hn (Finset.mem_powerset.mp ht)
  · intro d hd
    obtain ⟨hdmem, hcop⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hdmem).1
    have hsub : d.primeFactors ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hqd hdn, hn⟩
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, L2 n d hn hdn hcop⟩
  · intro s hs
    rfl

theorem L7 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n := by
  intro n hn
  unfold Erdos1052.IsUnitaryPerfect at hn
  obtain ⟨hsum, hpos⟩ := hn
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    intro hmem
    unfold Erdos1052.properUnitaryDivisors at hmem
    exact (Nat.lt_irrefl n) (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
  rw [← L6 n (Nat.ne_of_gt hpos), ← L1 n hpos, Finset.sum_insert hnot, hsum, two_mul]

theorem L8 : ∀ (n : ℕ) (s : Finset ℕ), s ⊆ n.primeFactors.erase 2 → 2 ^ s.card ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
  intro n s hs
  let f (q : ℕ) : ℕ := 1 + q ^ n.factorization q
  have hterm (q : ℕ) (hq : q ∈ n.primeFactors.erase 2) : 2 ∣ f q := by
    have hq' := Finset.mem_erase.mp hq
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hq'.2
    have ho : Odd (q ^ n.factorization q) := (hp.odd_of_ne_two hq'.1).pow
    obtain ⟨k, hk⟩ := ho
    refine ⟨k + 1, ?_⟩
    change 1 + q ^ n.factorization q = 2 * (k + 1)
    omega
  have hprod : ∀ t : Finset ℕ, t ⊆ n.primeFactors.erase 2 →
      2 ^ t.card ∣ ∏ q ∈ t, f q := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        intro ht
        have ha' : a ∈ n.primeFactors.erase 2 :=
          ht (Finset.mem_insert_self a t)
        have ht' : t ⊆ n.primeFactors.erase 2 := by
          intro q hq
          exact ht (Finset.mem_insert.mpr (Or.inr hq))
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
        exact mul_dvd_mul (hterm a ha') (ih ht')
  have hsub : s ⊆ n.primeFactors := by
    intro q hq
    exact (Finset.mem_erase.mp (hs hq)).2
  have hsplit :
      (∏ q ∈ n.primeFactors \ s, f q) * (∏ q ∈ s, f q) =
        ∏ q ∈ n.primeFactors, f q := by
    apply Finset.prod_sdiff <;> exact hsub
  change 2 ^ s.card ∣ ∏ q ∈ n.primeFactors, f q
  rw [← hsplit]
  obtain ⟨k, hk⟩ := hprod s hs
  refine ⟨(∏ q ∈ n.primeFactors \ s, f q) * k, ?_⟩
  rw [hk] <;> ac_rfl

theorem L9 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → ¬ Even n → n.primeFactors.card ≤ 1 := by
  intro n hn hodd
  have hnot : 2 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hmem
    apply hodd
    exact ⟨k, by omega⟩
  have hsub : n.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_, hp⟩
    rintro rfl
    exact hnot hp
  have hdiv := L8 n n.primeFactors hsub
  rw [L7 n hn] at hdiv
  by_contra hcard
  let k := n.primeFactors.card - 2
  have hk : n.primeFactors.card = 2 + k := by
    dsimp [k]
    omega
  have hpow : 4 ∣ (2 : ℕ) ^ n.primeFactors.card := by
    rw [hk, pow_add]
    exact ⟨2 ^ k, rfl⟩
  have hfour : 4 ∣ 2 * n := dvd_trans hpow hdiv
  obtain ⟨m, hm⟩ := hfour
  exact hodd ⟨m, by omega⟩

theorem L10 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → Even n ∧ 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
  intro n hn
  constructor
  · by_contra hodd
    have hc := L9 n hn hodd
    have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by
      omega
    have hprod := L7 n hn
    rcases hcases with hzero | hone
    · have hs := Finset.card_eq_zero.mp hzero
      simp only [hs, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hone
      have hcop : n.Coprime (n / n) := by
        rw [Nat.div_self hn.2]
        exact Nat.coprime_one_right n
      have hpow := L2 n n (Nat.ne_of_gt hn.2) (dvd_refl n) hcop
      simp only [hs, Finset.prod_singleton] at hpow hprod
      have h_one : n = 1 := by omega
      have hp : p ∈ n.primeFactors := by simp [hs]
      simpa [h_one, Nat.primeFactors_one] using hp
  · rw [← L7 n hn]
    exact L8 n (n.primeFactors.erase 2) (by intro p hp; exact hp)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R3.H3 := by
  intro n hn
  exact L10 n hn
