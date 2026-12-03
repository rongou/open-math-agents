import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1

/-!
KevinBigham's large-seed branch singles out the repeated prime congruent to two
modulo three. If this prime z divided the binary exponent a, the cofactor of
(2^(a/z))^z + 1 would supply a second prime of that class. Thus z does not
divide a. Lifting the exponent identifies the multiplicity of z in 2^a+1
with its multiplicity in 2^(z-1)-1. The complementary factor modulo three
forces this multiplicity to be odd. The two remaining bounds separate seeds
of multiplicity one from seeds satisfying cubic base-two Wieferich divisibility.
The exclusion and transfer allow arbitrary odd factors of a.
-/

-- Credit: @DanielZagaynov

namespace UnitaryPerfectFermatSeed

private theorem prime_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p,hp,h,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu,Nat.mul_mod] at hm
    have hp1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hp1] using hmu
    have hlt : u < m := by rw [hu]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
    obtain ⟨q,hq,hr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

/-- A prime congruent to two modulo three cannot be the sole such prime divisor
of x^z+1 when x is one modulo three and z is that prime. -/
theorem second_prime {x z : ℕ} (hz : z.Prime) (hzo : Odd z)
    (hz3 : z % 3 = 2) (hx3 : x % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ≠ z ∧ q ∣ x^z+1 := by
  let inst : Fact z.Prime := ⟨hz⟩
  have hdiv : x+1 ∣ x^z+1 := by simpa using hzo.nat_add_dvd_pow_add_pow x 1
  have hx13 : (x+1)%3=2 := by omega
  by_cases hzx : z ∣ x+1
  · have hnx : ¬ z ∣ x := by
      intro hd
      exact hz.not_dvd_one ((Nat.dvd_add_iff_right hd).2 hzx)
    obtain ⟨t,ht⟩ := hdiv
    have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at ht; omega
    have hval := padicValNat.pow_add_pow (p:=z) hzo (x:=x) (y:=1) hzx hnx hzo
    simp only [one_pow,ht,padicValNat.mul (by omega : x+1 ≠ 0) ht0,
      padicValNat.self hz.one_lt] at hval
    have hv : padicValNat z t = 1 := by omega
    obtain ⟨u,hu⟩ := dvd_of_one_le_padicValNat (p:=z) (n:=t) (by omega)
    have hu0 : u ≠ 0 := by intro h; simp [hu,h] at ht0
    have hzu : ¬ z ∣ u := by
      intro hd
      have hn := (dvd_iff_padicValNat_ne_zero hu0).mp hd
      rw [hu, padicValNat.mul hz.ne_zero hu0, padicValNat.self hz.one_lt] at hv
      omega
    have h1 : x^z % 3 = 1 := by rw [Nat.pow_mod,hx3]; simp
    have h2 : (x^z+1)%3=2 := by omega
    rw [ht,hu,Nat.mul_mod,hx13,Nat.mul_mod z u,hz3] at h2
    have hu3 : u % 3=2 := by omega
    obtain ⟨q,hq,hr,hd⟩ := prime_two_mod_three u hu3
    refine ⟨q,hq,hr,fun h => hzu (h ▸ hd),?_⟩
    rw [ht,hu]
    exact hd.trans ((dvd_mul_left u z).trans (dvd_mul_left (z*u) (x+1)))
  · obtain ⟨q,hq,hr,hd⟩ := prime_two_mod_three (x+1) hx13
    exact ⟨q,hq,hr,fun h => hzx (h ▸ hd),hd.trans hdiv⟩

/-- A single exceptional prime of the binary shift cannot divide its exponent. -/
theorem seed_not_dvd_index {a z : ℕ} (ha : 4 ∣ a) (hz : z.Prime)
    (hzo : Odd z) (hz3 : z % 3=2)
    (hunique : ∀ q : ℕ, q.Prime → q % 3=2 → q ∣ 2^a+1 → q=z) :
    ¬ z ∣ a := by
  rintro ⟨b,hb⟩
  have h2 : 2 ∣ a := (by decide : 2∣4).trans ha
  rw [hb] at h2
  have hb2 := (Nat.prime_two.dvd_mul.mp h2).resolve_left hzo.not_two_dvd_nat
  obtain ⟨k,hk⟩ := hb2
  have hx3 : 2^b % 3=1 := by
    rw [hk,pow_mul,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hr,hne,hd⟩ := second_prime hz hzo hz3 hx3
  rw [← pow_mul, Nat.mul_comm b z, ← hb] at hd
  exact hne (hunique q hq hr hd)

/-- When the exceptional prime cannot divide the exponent, the whole
multiplicity of the binary shift equals its base-two Fermat multiplicity. -/
theorem valuation_eq_fermat {a z : ℕ} (ha : 0 < a) (hz : z.Prime)
    (ho : Odd z) (hza : ¬ z ∣ a) (hd : z ∣ 2^a+1) :
    padicValNat z (2^a+1) = padicValNat z (2^(z-1)-1) := by
  let inst : Fact z.Prime := ⟨hz⟩
  have hz2 : ¬ z ∣ 2 := fun h => ho.not_two_dvd_nat
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).1 h).symm)
  have hpos := hz.two_le
  have hzbig : 2 < z := by
    obtain ⟨k,hk⟩ := ho
    omega
  have fgt : 1 < 2^(z-1) := Nat.one_lt_pow (by omega) (by decide)
  have bgt : 1 < 2^a := Nat.one_lt_pow (by omega) (by decide)
  have hF : z ∣ 2^(z-1)-1 := by
    have hu : (2 : ZMod z) ≠ 0 := fun h => hz2 ((ZMod.natCast_eq_zero_iff 2 z).1 h)
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
        ZMod.pow_card_sub_one_eq_one hu,sub_self]
  have pownz (k : ℕ) : ¬ z ∣ 2^k := fun h => hz2 (hz.dvd_of_dvd_pow h)
  have left := padicValNat.pow_sub_pow (p:=z) ho fgt hF (pownz _) ha.ne'
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hza, add_zero] at left
  let u := (z-1)/2
  have split : z-1 = 2*u := by obtain ⟨k,hk⟩ := ho; dsimp [u]; omega
  have hu : u ≠ 0 := by omega
  have hlu : u < z := by omega
  have hzu : ¬ z ∣ u := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h).not_gt hlu
  have fact : (2^a)^2-1 = (2^a-1)*(2^a+1) := by
    have hex : ∃ k, 2^a=k+1 := ⟨2^a-1,by omega⟩
    obtain ⟨k,hk⟩ := hex
    rw [hk, Nat.add_sub_cancel]
    rw [show (k+1)^2=k*(k+1+1)+1 by ring, Nat.add_sub_cancel]
  have hd2 : z ∣ (2^a)^2-1 := fact ▸ dvd_mul_of_dvd_right hd _
  have hzm : ¬ z ∣ 2^a-1 := by
    intro h
    have H := Nat.dvd_sub hd h
    exact hz2 (by simpa only [show (2^a+1)-(2^a-1)=2 by omega] using H)
  have right := padicValNat.pow_sub_pow (p:=z) ho (x:=(2^a)^2) (y:=1)
      (by nlinarith only [bgt]) hd2 (fun h => pownz a (hz.dvd_of_dvd_pow h)) hu
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hzu, add_zero, fact,
    padicValNat.mul (by omega : 2^a-1 ≠ 0) (by omega : 2^a+1 ≠ 0),
    padicValNat.eq_zero_of_not_dvd hzm,zero_add] at right
  rw [← right, ← left]
  congr 2
  rw [← pow_mul, ← pow_mul, ← pow_mul, split]
  congr 1
  ring

/-- A unique prime of residue two in a number of residue two has odd multiplicity. -/
theorem odd_multiplicity {m z : ℕ} (hm : m % 3=2) (hz : z.Prime)
    (hz3 : z % 3=2)
    (hunique : ∀ q : ℕ, q.Prime → q % 3=2 → q ∣ m → q=z) :
    Odd (padicValNat z m) := by
  let k := ordCompl[z] m
  have hk : z ^ padicValNat z m * k = m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self m z
    change z ^ m.factorization z * k = m at h
    rwa [Nat.factorization_def m hz] at h
  have hnk : ¬ z ∣ k := Nat.not_dvd_ordCompl hz (by omega)
  have hk2 : k % 3 ≠ 2 := by
    intro h
    obtain ⟨q,hq,hr,hd⟩ := prime_two_mod_three k h
    exact hnk ((hunique q hq hr (hd.trans (hk ▸ dvd_mul_left k _))) ▸ hd)
  rw [← hk,Nat.mul_mod] at hm
  by_contra he
  have hev : Even (padicValNat z m) := Nat.not_odd_iff_even.mp he
  obtain ⟨b,hb⟩ := hev
  have hpow : z ^ padicValNat z m % 3 = 1 := by
    rw [hb, ← two_mul, pow_mul, Nat.pow_mod (z^2), Nat.pow_mod z 2, hz3]
    norm_num
  simp [hpow] at hm
  contradiction

/-- Binary component of the unitary divisor product, as in the parent reduction. -/
private lemma binary_shift_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have hmem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hpos.ne'⟩
  have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem
  rw [hsum] at hd
  simpa only [Nat.factorization_def n Nat.prime_two, add_comm 1] using hd

/-- In the large-seed branch, the ordinary seed contributes exactly once.
The other possibility forces cubic base-two Wieferich divisibility. -/
theorem seed_cases {n z w : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmod : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S)
    (ha : 64 ∣ padicValNat 2 n) (heq : S={3967,z,w}) (hz3 : z % 3=2)
    (hd : z ∣ 2^padicValNat 2 n+1) (hlarge : 2097153 ≤ z)
    (hw : w ∈ ({15391,15619,16519,16651,17029,17839,18121,21031,22531} : Finset ℕ)) :
    let a := padicValNat 2 n
    ¬ z ∣ a ∧ padicValNat z (2^a+1) = padicValNat z (2^(z-1)-1) ∧
    Odd (padicValNat z (2^a+1)) ∧
    ((padicValNat z (2^a+1)=1 ∧ ¬ z^2 ∣ 2^(z-1)-1) ∨
      (3 ≤ padicValNat z (2^a+1) ∧ z^3 ∣ 2^(z-1)-1)) := by
  let a := padicValNat 2 n
  change z ∣ 2^a+1 at hd
  change 64 ∣ a at ha
  have hap : 0<a := by
    by_contra! hzero
    have he : a=0 := by omega
    have hbad : z ∣ 2 := by simpa [he] using hd
    have := Nat.le_of_dvd (by decide : 0<2) hbad
    omega
  have hz := ((hS z).1 (by simp [heq])).1
  have hzo := hz.odd_of_ne_two (by omega)
  have h4 : 4 ∣ a := (by decide : 4∣64).trans ha
  have hw3 : w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hu (q : ℕ) (hq : q.Prime) (hr : q%3=2) (hdq : q ∣ 2^a+1) : q=z := by
    have h2 : q ≠ 2 := by
      rintro rfl
      have hv : 2∣2^a := dvd_pow_self 2 hap.ne'
      have := (Nat.dvd_add_iff_right hv).2 hdq
      omega
    have h5 : q ≠ 5 := by
      rintro rfl
      obtain ⟨b,hb⟩ := h4
      have := Nat.dvd_iff_mod_eq_zero.mp hdq
      rw [hb,pow_mul,Nat.add_mod,Nat.pow_mod] at this
      norm_num at this
    have hqn := (hq.dvd_mul.mp (hdq.trans (binary_shift_dvd h hap))).resolve_left
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have hmem := hmod q hq h2 h5 hr hqn
    simp only [heq,Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl|hz'|rfl
    · omega
    · exact hz'
    · omega
  have hna := seed_not_dvd_index h4 hz hzo hz3 hu
  have he := valuation_eq_fermat hap hz hzo hna hd
  have h3 : (2^a+1)%3=2 := by
    obtain ⟨b,hb⟩ := h4
    rw [hb,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have ho := odd_multiplicity h3 hz hz3 hu
  let inst : Fact z.Prime := ⟨hz⟩
  have hF : 2^(z-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow (by omega : z-1≠0) (by decide : 1<2)
    omega
  refine ⟨hna,he,ho,?_⟩
  obtain ⟨k,hk⟩ := ho
  by_cases hone : padicValNat z (2^a+1)=1
  · exact Or.inl ⟨hone,fun hh => by
      have := (padicValNat_dvd_iff_le hF).mp hh
      omega⟩
  · have hthree : 3 ≤ padicValNat z (2^a+1) := by omega
    exact Or.inr ⟨hthree,(padicValNat_dvd_iff_le hF).mpr (he ▸ hthree)⟩

end UnitaryPerfectFermatSeed


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    (∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16519, 16651, 17029, 17839, 18121, 21031, 22531} : Finset ℕ) ∧
      ¬ z0 ∣ padicValNat 2 n ∧ padicValNat z0 (2 ^ padicValNat 2 n + 1) = padicValNat z0 (2 ^ (z0 - 1) - 1) ∧
      Odd (padicValNat z0 (2 ^ padicValNat 2 n + 1)) ∧ padicValNat z0 (2 ^ padicValNat 2 n + 1) = 1 ∧ ¬ z0 ^ 2 ∣ (2 ^ (z0 - 1) - 1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    (∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16519, 16651, 17029, 17839, 18121, 21031, 22531} : Finset ℕ) ∧
      ¬ z0 ∣ padicValNat 2 n ∧ padicValNat z0 (2 ^ padicValNat 2 n + 1) = padicValNat z0 (2 ^ (z0 - 1) - 1) ∧
      Odd (padicValNat z0 (2 ^ padicValNat 2 n + 1)) ∧ 3 ≤ padicValNat z0 (2 ^ padicValNat 2 n + 1) ∧ z0 ^ 3 ∣ (2 ^ (z0 - 1) - 1)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hu hsquare S hs hprod h3 h5 h7 h19 h31 h223 h607 h3967 hsmall hmod hodd hseven hlist hno31 ha h4096 h8192 hc h79 h81 h16 h19' v79 v81 v16 v19 candidates
  obtain ⟨z,w,heq,hres,hd,heven,hl,hw⟩ := candidates
  obtain ⟨hna,hv,ho,hlow|hhigh⟩ := UnitaryPerfectFermatSeed.seed_cases hu hs
    (fun q hq h2 h5' hr hqn => (hmod q hq h2 h5' hr hqn).1) ha heq hres hd hl hw
  · exact (hA n hu hsquare S hs hprod h3 h5 h7 h19 h31 h223 h607 h3967 hsmall hmod hodd hseven hlist hno31 ha h4096 h8192 hc h79 h81 h16 h19' v79 v81 v16 v19
      ⟨z,w,heq,hres,hd,heven,hl,hw,hna,hv,ho,hlow⟩).trans (le_max_left _ _)
  · exact (hB n hu hsquare S hs hprod h3 h5 h7 h19 h31 h223 h607 h3967 hsmall hmod hodd hseven hlist hno31 ha h4096 h8192 hc h79 h81 h16 h19' v79 v81 v16 v19
      ⟨z,w,heq,hres,hd,heven,hl,hw,hna,hv,ho,hhigh⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R1
