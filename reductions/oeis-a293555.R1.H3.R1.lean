import OMAReductions.R_oeis_a293555_R1

-- Credit: @AlbertYe2
namespace OMA.R_oeis_a293555_R1_H3_R1

open OMA.S_oeis_a293555

/-- The previous record uses the same primes. -/
def H1 : Prop := ∀ m j : ℕ, 6276270 < m → j < m →
  IsRecord A010846 m → IsRecord A243822 j →
  (j.primeFactors = m.primeFactors) → ¬ j ∣ m → j.divisors.card < m.divisors.card →
  A243822 j < A243822 m

/-- The previous record uses a proper subset of the primes. -/
def H2 : Prop := ∀ m j : ℕ, 6276270 < m → j < m →
  IsRecord A010846 m → IsRecord A243822 j →
  (j.primeFactors ⊂ m.primeFactors) → ¬ j ∣ m → j.divisors.card < m.divisors.card →
  A243822 j < A243822 m

/-- The previous record uses at least one additional prime. -/
def H3 : Prop := ∀ m j : ℕ, 6276270 < m → j < m →
  IsRecord A010846 m → IsRecord A243822 j →
  (¬ j.primeFactors ⊆ m.primeFactors) → ¬ j ∣ m → j.divisors.card < m.divisors.card →
  A243822 j < A243822 m

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a293555_R1.H3 := by
  intro same proper outside
  let counted (n : ℕ) : Finset ℕ :=
    (Finset.Ico 1 n).filter (fun x => rad x ∣ n ∧ ¬ x ∣ n)

  /- Multiplication by the cofactor embeds all supported nondivisors below the smaller number. -/
  have scaled_counted_subset {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
      (counted k).image (fun x => x * d) ⊆ counted (k*d) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hx1, hxk⟩, hrad, hnot⟩ := (Finset.mem_filter.mp hx).imp_left Finset.mem_Ico.mp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hx1 hd, Nat.mul_lt_mul_of_pos_right hxk hd⟩, ?_, ?_⟩
    · apply (Nat.prod_primeFactors_dvd_iff (Nat.mul_ne_zero hk.ne' hd.ne')).mpr
      rw [Nat.primeFactors_mul (by omega) hd.ne', Nat.primeFactors_mul hk.ne' hd.ne']
      exact Finset.union_subset_union ((Nat.prod_primeFactors_dvd_iff hk.ne').mp hrad) fun _ h => h
    · exact fun bad => hnot ((Nat.mul_dvd_mul_iff_right hd).mp bad)

  have score_mono_of_dvd {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hdvd : k ∣ m) :
      A243822 k ≤ A243822 m := by
    obtain ⟨d, rfl⟩ := hdvd
    have hd : 0 < d := Nat.pos_of_mul_pos_left hm
    have hcard := Finset.card_le_card (scaled_counted_subset hk hd)
    rwa [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_right hd he)] at hcard

  /- Given a prime divisor of the excluded cofactor, one further prime power fits below
  the modulus and cannot occur in the image of multiplication by the cofactor. -/
  have missed_prime_power {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
      (hcard : 3 ≤ m.primeFactors.card) : ∃ w ∈ counted m, ¬ p ∣ w := by
    have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
    have ht : 1 < (m.primeFactors.erase p).card := by
      rw [Finset.card_erase_of_mem hpmem]
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp ht
    obtain ⟨q, r, hq, hr, hqr⟩ : ∃ q r, q ∈ m.primeFactors.erase p ∧
        r ∈ m.primeFactors.erase p ∧ q < r := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, ha, hb, h⟩
      · exact ⟨b, a, hb, ha, h⟩
    obtain ⟨hqp, hqm⟩ := Finset.mem_erase.mp hq
    obtain ⟨_, hrm⟩ := Finset.mem_erase.mp hr
    have hqpr := Nat.prime_of_mem_primeFactors hqm
    have hrpr := Nat.prime_of_mem_primeFactors hrm
    let e := m.factorization q
    have hqe : q^e ∣ m := (hqpr.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
    have hc : (q^e).Coprime r := ((Nat.coprime_primes hqpr hrpr).mpr hqr.ne).pow_left e
    have hprod : q^e*r ∣ m := hc.mul_dvd_of_dvd_of_dvd hqe (Nat.dvd_of_mem_primeFactors hrm)
    have hlt : q^(e+1) < m := by
      rw [pow_succ]
      exact (Nat.mul_lt_mul_of_pos_left hqr (pow_pos hqpr.pos _)).trans_le (Nat.le_of_dvd hm hprod)
    refine ⟨q^(e+1), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pow_pos hqpr.pos _, hlt⟩, ?_, ?_⟩, ?_⟩
    · simpa [rad, Nat.primeFactors_pow _ (Nat.succ_ne_zero e), hqpr.primeFactors] using
        Nat.dvd_of_mem_primeFactors hqm
    · exact fun h => Nat.not_succ_le_self e ((hqpr.pow_dvd_iff_le_factorization hm.ne').mp h)
    · exact fun h => hqp.symm ((Nat.prime_dvd_prime_iff_eq hp hqpr).mp (hp.dvd_of_dvd_pow h))

  /- At a modulus with at least three distinct prime factors, every positive proper
  divisor has strictly smaller A243822 score. -/
  have score_lt_of_proper_dvd {k m : ℕ} (hk : 0 < k) (hlt : k < m) (hdvd : k ∣ m)
      (hcard : 3 ≤ m.primeFactors.card) : A243822 k < A243822 m := by
    obtain ⟨d, rfl⟩ := hdvd
    have hd : 1 < d := by
      by_contra! hh
      exact hlt.not_ge (by simpa using Nat.mul_le_mul_left k hh)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd.ne'
    have hm : 0 < k*d := hk.trans hlt
    obtain ⟨w, hw, hwp⟩ := missed_prime_power hm hp (hpd.trans (dvd_mul_left d k)) hcard
    have hsub := scaled_counted_subset hk (Nat.zero_lt_of_lt hd)
    have hss := (Finset.ssubset_iff_of_subset hsub).mpr (show ∃ y ∈ counted (k*d),
        y ∉ (counted k).image (fun x => x*d) from ⟨w, hw, by
          rintro h
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
          exact hwp (hpd.trans (dvd_mul_left d x))⟩)
    have hcount := Finset.card_lt_card hss
    rwa [Finset.card_image_of_injective _ (fun _ _ he =>
      Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hd) he)] at hcount

  /- Each supported integer has one bounded exponent for every prime of the support. -/
  have supported_count_le_pow {n t : ℕ} (hb : n < 2 ^ (t + 1)) :
      A010846 n ≤ (t + 1) ^ n.primeFactors.card := by
    classical
    let S := (Finset.Icc 1 n).filter (fun k : ℕ => k.primeFactors ⊆ n.primeFactors)
    have spec (x : S) :
        0 < (x : ℕ) ∧ (x : ℕ) ≤ n ∧ (x : ℕ).primeFactors ⊆ n.primeFactors := by
      obtain ⟨hx, hs⟩ := Finset.mem_filter.mp x.property
      obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hx
      exact ⟨hpos, hle, hs⟩
    have bounded (x : S) (p : n.primeFactors) : (x : ℕ).factorization p < t + 1 := by
      have hp := Nat.prime_of_mem_primeFactors p.property
      have hd : (p : ℕ) ^ (x : ℕ).factorization p ∣ (x : ℕ) :=
        (hp.pow_dvd_iff_le_factorization (spec x).1.ne').mpr le_rfl
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      calc
        2 ^ (x : ℕ).factorization p ≤ (p : ℕ) ^ (x : ℕ).factorization p :=
          Nat.pow_le_pow_left hp.two_le _
        _ ≤ (x : ℕ) := Nat.le_of_dvd (spec x).1 hd
        _ ≤ n := (spec x).2.1
        _ < 2 ^ (t + 1) := hb
    let key (x : S) (p : n.primeFactors) : Fin (t + 1) :=
      ⟨(x : ℕ).factorization p, bounded x p⟩
    have inj : Function.Injective key := by
      intro x y hxy
      apply Subtype.ext
      apply Nat.factorization_inj (spec x).1.ne' (spec y).1.ne'
      ext q
      by_cases hq : q ∈ n.primeFactors
      · exact congrArg Fin.val (congrFun hxy ⟨q, hq⟩)
      · have hx : q ∉ (x : ℕ).factorization.support := fun h => hq ((spec x).2.2 h)
        have hy : q ∉ (y : ℕ).factorization.support := fun h => hq ((spec y).2.2 h)
        exact (Finsupp.notMem_support_iff.mp hx).trans (Finsupp.notMem_support_iff.mp hy).symm
    calc
      A010846 n = Fintype.card S := by simp [A010846, S]
      _ ≤ Fintype.card (n.primeFactors → Fin (t + 1)) := Fintype.card_le_of_injective key inj
      _ = (t + 1) ^ n.primeFactors.card := by simp

  have two_prime_upper {n t : ℕ} (hb : n < 2 ^ (t + 1))
      (hcard : n.primeFactors.card ≤ 2) : A010846 n ≤ (t + 1) ^ 2 :=
    (supported_count_le_pow hb).trans (Nat.pow_le_pow_right (by omega) hcard)

  let triples : Finset (Fin 4 × Fin 4 × Fin 3) :=
    Finset.univ.filter fun x => 3*x.1.val + 3*x.2.1.val + 4*x.2.2.val ≤ 10

  have triples_card : triples.card = 17 := by decide

  let aExp (i j : ℕ) : ℕ := if i ≤ j then 2*(j-i) else 2*(i-j)-1
  let bExp (i j : ℕ) : ℕ := min i j

  have exp_bound {t i j : ℕ} (hi : i < (t-9)/2) (hj : j < (t-9)/2) :
      aExp i j + 2*bExp i j ≤ t-11 := by
    unfold aExp bExp
    by_cases h : i ≤ j
    · simp [h]
      omega
    · simp [h, min_eq_right (by omega : j ≤ i)]
      omega

  have exp_inj {i j i' j' : ℕ} (ha : aExp i j = aExp i' j')
      (hb : bExp i j = bExp i' j') : i = i' ∧ j = j' := by
    unfold aExp at ha
    unfold bExp at hb
    by_cases h : i ≤ j <;> by_cases h' : i' ≤ j' <;>
      simp only [h,h',↓reduceIte] at ha <;> omega

  let number (a b c d e : ℕ) : ℕ := 2^a * 3^b * 5^c * 7^d * 11^e

  have number_factorization (a b c d e : ℕ) :
      (number a b c d e).factorization =
        Finsupp.single 2 a + Finsupp.single 3 b + Finsupp.single 5 c +
          Finsupp.single 7 d + Finsupp.single 11 e := by
    unfold number
    repeat' rw [Nat.factorization_mul (by positivity) (by positivity)]
    rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]

  have number_inj {a b c d e a' b' c' d' e' : ℕ}
      (h : number a b c d e = number a' b' c' d' e') :
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
    have hf := congrArg Nat.factorization h
    simp only [number_factorization] at hf
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [Finsupp.single_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hf
    · simpa [Finsupp.single_apply] using congrArg (fun f : ℕ →₀ ℕ => f 3) hf
    · simpa [Finsupp.single_apply] using congrArg (fun f : ℕ →₀ ℕ => f 5) hf
    · simpa [Finsupp.single_apply] using congrArg (fun f : ℕ →₀ ℕ => f 7) hf
    · simpa [Finsupp.single_apply] using congrArg (fun f : ℕ →₀ ℕ => f 11) hf

  have number_primes (a b c d e : ℕ) :
      (number a b c d e).primeFactors ⊆ ({2,3,5,7,11} : Finset ℕ) := by
    intro p hp
    by_contra hn
    have hne : (number a b c d e).factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    apply hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases hn with ⟨h2,h3,h5,h7,h11⟩
    rw [number_factorization]
    simp [Ne.symm h2, Ne.symm h3, Ne.symm h5, Ne.symm h7, Ne.symm h11]

  have number_bound (a b c d e : ℕ) :
      number a b c d e ≤ 2^(a+2*b+3*c+3*d+4*e) := by
    unfold number
    rw [pow_add, pow_add, pow_add, pow_add, pow_mul 2 2, pow_mul 2 3, pow_mul 2 3, pow_mul 2 4]
    gcongr <;> decide

  /- Among numbers below a power of two, this explicit five-prime choice yields
  more supported integers than the quadratic upper bound for two primes. -/
  have regular_lower_five_primes (t : ℕ) (ht : 22 ≤ t) :
      (t+1)^2 < A010846 (2310 * 2^(t-12)) := by
    let N := (t-9)/2
    let m : ℕ := 2310 * 2^(t-12)
    let S := (Finset.Icc 1 m).filter (fun k => k.primeFactors ⊆ m.primeFactors)
    have hm : 0 < m := by dsimp [m]; positivity
    have hpow : 2^(t-1) ≤ m := by
      have hsplit : t-1 = 11+(t-12) := by omega
      rw [hsplit, pow_add]
      exact Nat.mul_le_mul_right _ (by decide : 2^11 ≤ 2310)
    have hsmall : ({2,3,5,7,11} : Finset ℕ) ⊆ m.primeFactors := by
      have seed : ({2,3,5,7,11} : Finset ℕ) ⊆ (2310 : ℕ).primeFactors := by
        intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          exact Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
      exact seed.trans (Nat.primeFactors_mono (dvd_mul_right _ _) hm.ne')
    let f (v : Fin N × Fin N × {x // x ∈ triples}) : {x // x ∈ S} := by
      obtain ⟨i,j,⟨⟨c,d,e⟩,htri⟩⟩ := v
      let k := number (aExp i.val j.val) (bExp i.val j.val) c.val d.val e.val
      have htri' : 3*c.val + 3*d.val + 4*e.val ≤ 10 :=
        (Finset.mem_filter.mp htri).2
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · change 0 < k
        dsimp [k,number]
        positivity
      · have hpair := exp_bound i.isLt j.isLt
        have htotal : aExp i.val j.val + 2*bExp i.val j.val +
            3*c.val + 3*d.val + 4*e.val ≤ t-1 := by omega
        exact (number_bound _ _ _ _ _).trans ((Nat.pow_le_pow_right (by decide) htotal).trans hpow)
      · exact (number_primes _ _ _ _ _).trans hsmall
    have hinj : Function.Injective f := by
      rintro ⟨i,j,⟨⟨c,d,e⟩,htri⟩⟩ ⟨i',j',⟨⟨c',d',e'⟩,htri'⟩⟩ hh
      have hnum := congrArg Subtype.val hh
      change number (aExp i.val j.val) (bExp i.val j.val) c.val d.val e.val =
        number (aExp i'.val j'.val) (bExp i'.val j'.val) c'.val d'.val e'.val at hnum
      obtain ⟨ha,hb,hc,hd,he⟩ := number_inj hnum
      obtain ⟨hi,hj⟩ := exp_inj ha hb
      have hii : i = i' := Fin.ext hi
      have hjj : j = j' := Fin.ext hj
      have hcc : c = c' := Fin.ext hc
      have hdd : d = d' := Fin.ext hd
      have hee : e = e' := Fin.ext he
      subst i' j' c' d' e'
      rfl
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,triples_card] at hcard
    have hN : t+1 ≤ 4*N := by dsimp [N]; omega
    have hpos : 0 < N := by dsimp [N]; omega
    have hstrict : (4*N)^2 < N * (N * 17) := by
      calc
        _ = N*N*16 := by ring
        _ < N*N*17 := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.mul_pos hpos hpos)
        _ = _ := by ring
    exact (Nat.pow_le_pow_left hN 2).trans_lt (hstrict.trans_le hcard)

  /- De Vlieger's counting identity, with the convention that both counts vanish at zero. -/
  have regular_eq_semidivisor_add_divisors (n : ℕ) :
      A010846 n = A243822 n + n.divisors.card := by
    by_cases hz : n = 0
    · subst n
      simp [A010846,A243822]
    let S := (Finset.Icc 1 n).filter fun k => k.primeFactors ⊆ n.primeFactors
    have hn := Nat.pos_of_ne_zero hz
    have contained : n.divisors ⊆ S := by
      intro k hk
      have hkn := Nat.dvd_of_mem_divisors hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hkn hn, Nat.le_of_dvd hn hkn⟩, Nat.primeFactors_mono hkn hz⟩
    have diff : S \ n.divisors = counted n := by
      ext k
      have div_iff : k ∈ n.divisors ↔ k ∣ n :=
        ⟨Nat.dvd_of_mem_divisors, fun hd => Nat.mem_divisors.mpr ⟨hd,hz⟩⟩
      simp only [S,counted,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico,
        div_iff]
      rw [← Nat.prod_primeFactors_dvd_iff hz]
      change ((1 ≤ k ∧ k ≤ n) ∧ rad k ∣ n) ∧ ¬ k ∣ n ↔
        (1 ≤ k ∧ k < n) ∧ rad k ∣ n ∧ ¬ k ∣ n
      constructor
      · rintro ⟨⟨⟨hk1,hkn⟩,hr⟩,hd⟩
        have hne : k ≠ n := by rintro rfl; exact hd dvd_rfl
        exact ⟨⟨hk1,lt_of_le_of_ne hkn hne⟩,hr,hd⟩
      · rintro ⟨⟨hk1,hkn⟩,hr,hd⟩
        exact ⟨⟨⟨hk1,hkn.le⟩,hr⟩,hd⟩
    change S.card = (counted n).card + n.divisors.card
    simpa only [diff] using (Finset.card_sdiff_add_card_eq_card contained).symm

  /- Every regular-count record from 2^22 on has at least three prime factors. -/
  have regular_record_three_primes {n : ℕ} (hn : 2^22 ≤ n) (hr : IsRecord A010846 n) :
      3 ≤ n.primeFactors.card := by
    let t := n.log2
    have hp : n ≠ 0 := by omega
    have ht : 22 ≤ t := (Nat.le_log2 hp).2 hn
    have hU : n < 2^(t+1) := Nat.lt_log2_self
    let earlier := 2310 * 2^(t-12)
    have hep : 0 < earlier := by dsimp [earlier]; positivity
    have he : earlier < n := by
      apply lt_of_lt_of_le _ (Nat.log2_self_le hp)
      change 2310 * 2^(t-12) < 2^t
      have hsplit : t = 12+(t-12) := by omega
      calc
        _ < 2^12 * 2^(t-12) :=
          Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) _)
        _ = 2^t := by rw [← pow_add, ← hsplit]
    by_contra! small
    have lb := regular_lower_five_primes t ht
    have ub := two_prime_upper hU (by omega : n.primeFactors.card ≤ 2)
    exact (not_lt_of_ge ub) (lb.trans (hr.2 earlier hep he))

  /- Any smaller index that prevents a regular record from being a semidivisor
  record has fewer divisors and cannot itself divide the regular record. -/
  have smaller_record_obstruction {m k : ℕ} (hm : 2^22 ≤ m) (hk : 0 < k) (hkm : k < m)
      (reg : ∀ j, 1 ≤ j → j < m → A243822 j + j.divisors.card < A243822 m + m.divisors.card)
      (semi : A243822 m ≤ A243822 k) :
      ¬ k ∣ m ∧ k.divisors.card < m.divisors.card := by
    have hrecord : IsRecord A010846 m := by
      refine ⟨by omega,?_⟩
      intro j hj hjm
      rw [regular_eq_semidivisor_add_divisors, regular_eq_semidivisor_add_divisors]
      exact reg j hj hjm
    have hcard := regular_record_three_primes hm hrecord
    constructor
    · exact fun hkm' => (score_lt_of_proper_dvd hk hkm hkm' hcard).not_ge semi
    · have hreg := reg k hk hkm
      omega

  /- The downward comparison only has to rule out earlier semidivisor
  records that do not divide the new index and have fewer divisors. -/
  have regular_record_comparison {m : ℕ} (hm : 2^22 ≤ m)
      (reg : ∀ j, 1 ≤ j → j < m → A243822 j + j.divisors.card < A243822 m + m.divisors.card) :
      IsRecord A243822 m ↔ ∀ j < m, IsRecord A243822 j → ¬ j ∣ m →
        j.divisors.card < m.divisors.card → A243822 j < A243822 m := by
    constructor
    · intro h j hj hjr _ _
      exact h.2 j hjr.1 hj
    · intro compare
      refine ⟨by omega,?_⟩
      intro k hk hkm
      by_contra! bad
      classical
      have existsBad : ∃ j, 1 ≤ j ∧ j < m ∧ A243822 m ≤ A243822 j := ⟨k,hk,hkm,bad⟩
      let j := Nat.find existsBad
      obtain ⟨hj,hjm,hbad⟩ := Nat.find_spec existsBad
      have hjr : IsRecord A243822 j := by
        refine ⟨hj,?_⟩
        intro l hl hlj
        have lstrict : A243822 l < A243822 m := by
          apply lt_of_not_ge
          intro hlbad
          exact (Nat.find_min existsBad hlj) ⟨hl,hlj.trans hjm,hlbad⟩
        exact lstrict.trans_le hbad
      obtain ⟨ndvd,htau⟩ := smaller_record_obstruction hm hj hjm reg hbad
      exact (compare j hjm hjr ndvd htau).not_ge hbad
  intro m hm reg
  have regular : IsRecord A010846 m := by
    refine ⟨by omega,?_⟩
    intro j hj hjm
    rw [regular_eq_semidivisor_add_divisors,regular_eq_semidivisor_add_divisors]
    exact reg j hj hjm
  apply (regular_record_comparison (by omega : 2^22 ≤ m) reg).2
  intro j hj jr nondivisor fewerDivisors
  by_cases hsub : j.primeFactors ⊆ m.primeFactors
  · by_cases heq : j.primeFactors = m.primeFactors
    · exact same m j hm hj regular jr heq nondivisor fewerDivisors
    · exact proper m j hm hj regular jr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,heq⟩)
        nondivisor fewerDivisors
  · exact outside m j hm hj regular jr hsub nondivisor fewerDivisors

end OMA.R_oeis_a293555_R1_H3_R1
