import OMAStatements.S_oeis_a260406
import Mathlib

/-!
Reduction of the A260406 intersection conjecture to local prime-power tests.
The residual exponent is positive, as at the OEIS source; see review #154760
for the zero-exponent defect in R1.H2. We prove divisibility by four via the
Jacobi symbol, exclude the residues 1 and 8 modulo nine, and replace the
single large-exponent test by equivalent tests at the prime-power factors.
For each prime p, the exponent shrinks from m to gcd(m,p−1). This forces
every repeated prime factor of m^4−1 to be a base-2 Wieferich prime.
For a factorization m−1=p^k*c the predecessor cofactor gives a sharper test,
with the additional gcd against c+1. Checking this stronger test for c≤7
leaves only m=16, a power of two.
The power-of-two and odd branches are credited to ptc-prover-bot, PR #154361.
DavidHallgren's A000215.R1, reused in A000215.R2, already proves divisibility
by four and prime-power compression on the upper factor m²+1.
-/

namespace OMA.R_oeis_a260406_R2

theorem four_dvd_of_square_add_one_dvd (m : ℕ) (he : Even m)
    (hd : m^2+1 ∣ 2^m-1) : 4 ∣ m := by
  obtain ⟨t, ht⟩ := he
  by_contra h4
  have hm4 : m % 4 = 2 := by omega
  have hm8 : m % 8 = 2 ∨ m % 8 = 6 := by omega
  have hM8 : (m^2+1) % 8 = 5 := by
    rw [Nat.add_mod, Nat.pow_mod]
    rcases hm8 with h | h <;> simp [h]
  have ho : Odd (m^2+1) := by
    rw [Nat.odd_iff, Nat.add_mod, Nat.pow_mod]
    have : m % 2 = 0 := by omega
    simp [this]
  have hJ : jacobiSym 2 (m^2+1) = -1 := by
    rw [jacobiSym.at_two ho]
    have hc : (m^2+1 : ℕ) = (m^2+1) % 8 + (m^2+1) / 8 * 8 :=
      (Nat.mod_add_div _ _).symm.trans (by rw [mul_comm 8])
    have hz : ((m^2+1 : ℕ) : ZMod 8) = 5 := by
      rw [hc,hM8]
      push_cast
      simp [show (8 : ZMod 8) = 0 by decide]
    rw [hz]
    decide
  obtain ⟨p, hp, hpd, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro hp'
    subst p
    obtain ⟨a,ha⟩ := ho
    omega
  have hs : (m : ZMod p)^2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (m^2+1) p).mpr hpd
    push_cast at hz
    linear_combination hz
  have hpD := hpd.trans hd
  have hpow : (2 : ZMod p)^m = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^m-1) p).mpr hpD
    rw [Nat.cast_sub Nat.one_le_two_pow] at hz
    push_cast at hz
    linear_combination hz
  have hS : ((2 : ZMod p)^t)^2 = 1 := by rw [← pow_mul, show t*2=m by omega, hpow]
  have hSq : IsSquare ((2 : ZMod p)^t) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hS.trans (one_pow 2).symm) with h | h
    · rw [h]
      exact IsSquare.one
    · rw [h]
      exact ⟨(m : ZMod p), by simpa only [pow_two] using hs.symm⟩
  obtain ⟨u, hu⟩ := hSq
  have ho' : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := ho'
  have hne2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hmp : 0 < m := by omega
    rw [hz,zero_pow hmp.ne'] at hpow
    exact zero_ne_one hpow
  have hne : (2 : ZMod p)^k ≠ 0 := pow_ne_zero _ hne2
  have hSquare2 : IsSquare (2 : ZMod p) := by
    use u / (2 : ZMod p)^k
    rw [← sq]
    rw [← sq] at hu
    have hu' : (2 : ZMod p) * ((2 : ZMod p)^k)^2 = u^2 := by
      rw [← hu, hk, pow_add, pow_one, ← pow_mul, mul_comm k 2]
      ring
    rw [div_pow, ← hu']
    field_simp
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hpJ (by exact_mod_cast hSquare2)



theorem fermat_lift (m p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hd : p^k ∣ 2^m - 1) :
    p^k ∣ 2^(m.gcd (p-1)) - 1 := by
  let Z := ZMod (p^k)
  have hcop : Nat.Coprime 2 (p^k) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right _
  have hpow : (2 : Z)^m = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^m-1) (p^k)).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hφ : (2 : Z)^((p^k).totient) = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ (p^k)).mpr (Nat.ModEq.pow_totient hcop)
  have horder : orderOf (2 : Z) ∣ m := orderOf_dvd_of_pow_eq_one hpow
  have hod := orderOf_dvd_of_pow_eq_one hφ
  have ht : (p^k).totient = p^(k-1)*(p-1) := Nat.totient_prime_pow hp hk
  rw [ht] at hod
  have hcop' : Nat.Coprime (orderOf (2 : Z)) p :=
    ((hp.coprime_iff_not_dvd.mpr hpm).of_dvd_right horder).symm
  have horder' := (hcop'.pow_right (k-1)).dvd_of_dvd_mul_left hod
  have hpow' : (2 : Z)^(m.gcd (p-1)) = 1 := by
    obtain ⟨k,hk⟩ := Nat.dvd_gcd horder horder'
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  exact sub_eq_zero.mpr hpow'

theorem fermat_lift_of_intersection (m p k : ℕ) (hm : 0 < m) (he : Even m) (hp : p.Prime) (hk : 0 < k)
    (hd : m^4-1 ∣ 2^m-1) (hdp : p^k ∣ m^4-1) : p^k ∣ 2^(m.gcd (p-1))-1 := by
  have hpD : p ∣ m^4-1 := (dvd_pow_self _ hk.ne').trans hdp
  have hpND : ¬ p ∣ m := by
    intro hd
    have h₂ := (Nat.dvd_sub (show p ∣ m^4 from hd.trans (dvd_pow_self _ (by decide : 4 ≠ 0))) hpD)
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hm)] at h₂
    exact hp.not_dvd_one h₂
  have hp2 : p ≠ 2 := by
    intro hh
    exact hpND (hh.symm ▸ even_iff_two_dvd.mp he)
  exact fermat_lift m p k hp hk hp2 hpND (hdp.trans hd)


theorem exclusion_nine (m : ℕ) (hm : 0 < m) (he : Even m)
    (hd : m^4-1 ∣ 2^m-1) : m%9 ≠ 1 ∧ m%9 ≠ 8 := by
  have hne : m^4 ≠ 0 := pow_ne_zero _ hm.ne'
  have hone : 1 ≤ m^4 := Nat.one_le_pow _ _ hm
  have no9 : ¬ 9 ∣ m^4-1 := by
    intro hd9
    have h := fermat_lift_of_intersection m 3 2 hm he Nat.prime_three (by decide) hd hd9
    have h' := h.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (Nat.gcd_dvd_right m (3-1)))
    norm_num at h'
  constructor <;> intro hres <;> apply no9 <;>
    have hh := Nat.pow_mod m 4 9 <;> rw [hres] at hh <;> norm_num at hh <;> omega

theorem prime_power_criterion (m : ℕ) (hm : 1 < m) (he : Even m) :
    m^4-1 ∣ 2^m-1 ↔
      ∀ p ∈ (m^4-1).primeFactors, p^((m^4-1).factorization p) ∣ 2^(m.gcd (p-1))-1 := by
  constructor
  · intro hd p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have heq : 0 < (m^4-1).factorization p := by
      have hh : p ∈ (m^4-1).factorization.support := by simpa only [Nat.support_factorization]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
    exact fermat_lift_of_intersection m p _ (by omega) he hpr heq hd (Nat.ordProj_dvd _ _)
  · intro h
    have ha : m^4-1 ≠ 0 := by
      have hh : 1 < m^4 := one_lt_pow₀ hm (by decide)
      omega
    have hb : 2^m-1 ≠ 0 := by
      have hh : 1 < 2^m := one_lt_pow₀ (by decide) (by omega)
      omega
    apply (Nat.factorization_prime_le_iff_dvd ha hb).mp
    intro p hp
    by_cases hmem : p ∈ (m^4-1).primeFactors
    · apply (hp.pow_dvd_iff_le_factorization hb).mp
      exact (h p hmem).trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (Nat.gcd_dvd_left m (p-1)))
    · have hz : (m^4-1).factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization]
      rw [hz]
      exact Nat.zero_le _

theorem predecessor_cofactor_test (m p k c : ℕ) (hm : 0 < m) (he : Even m)
    (hp : p.Prime) (hk : 0 < k) (hf : m-1=p^k*c) (hd : m^4-1 ∣ 2^m-1) :
    p^k ∣ 2^(m.gcd ((p-1).gcd (c+1)))-1 := by
  have hdd : p^k ∣ m^4-1 :=
    (show p^k ∣ m-1 by exact ⟨c,hf⟩).trans (Nat.sub_one_dvd_pow_sub_one m 4)
  let d := m.gcd (p-1)
  have dp : d ∣ p-1 := Nat.gcd_dvd_right _ _
  have dm : d ∣ m := Nat.gcd_dvd_left _ _
  have hloc : p^k ∣ 2^d-1 := fermat_lift_of_intersection m p k hm he hp hk hd hdd
  have p1 : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp.one_le).mpr dp).symm
  have dco : d ∣ c+1 := by
    have hcom : m ≡ c+1 [MOD d] := calc
      m = p^k*c+1 := by omega
      _ ≡ 1^k*c+1 [MOD d] := ((p1.pow k).mul_right c).add_right 1
      _ = c+1 := by simp
    exact Nat.modEq_zero_iff_dvd.mp (hcom.symm.trans (Nat.modEq_zero_iff_dvd.mpr dm))
  have hgd : d ∣ m.gcd ((p-1).gcd (c+1)) := Nat.dvd_gcd dm (Nat.dvd_gcd dp dco)
  exact hloc.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hgd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_predecessor_cofactor (m p k c : ℕ) (hm : 0 < m) (h4 : 4 ∣ m)
    (hp : p.Prime) (hk : 0 < k) (hf : m-1=p^k*c) (hc : c ≤ 7) (hd : m^4-1 ∣ 2^m-1) :
    m=16 := by
  have he : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have hd' := predecessor_cofactor_test m p k c hm he hp hk hf hd
  have hbound : p^k ∣ 2^(c+1)-1 := hd'.trans
    (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  have hpw : 2 ≤ p^k := by
    calc
      2 ≤ p := hp.two_le
      _ = p^1 := by simp
      _ ≤ p^k := Nat.pow_le_pow_right hp.pos (by omega)
  have hlt : p^k < 256 := by
    have hle := Nat.le_of_dvd (show 0 < 2^(c+1)-1 by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ c+1 by omega)
      omega) hbound
    have h256 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show c+1 ≤ 8 by omega)
    omega
  have hC : c % 2 = 1 := by
    by_contra! hh
    have h2 : 2 ∣ c := by omega
    have hd2 : 2 ∣ m-1 := hf.symm ▸ (dvd_mul_of_dvd_right h2 (p^k))
    have hme := even_iff_two_dvd.mp he
    omega
  have cert : ∀ c : Fin 8, ∀ d : Fin 256, c.val % 2 = 1 → 2 ≤ d.val →
      d.val ∣ 2^(c.val+1)-1 → 4 ∣ d.val*c.val+1 →
      (d.val*c.val+1)^4-1 ∣ 2^(d.val*c.val+1)-1 →
      d.val*c.val+1 = 16 := by decide
  have hm' : m = p^k*c+1 := by omega
  have hres := cert ⟨c,by omega⟩ ⟨p^k,hlt⟩ hC hpw hbound (hm' ▸ h4) (hm' ▸ hd)
  simpa only [← hm'] using hres

-- The following power-of-two and odd cases are adapted from ptc-prover-bot, PR #154361.
lemma two_pow_sub_one_dvd_iff (a b : ℕ) : 2 ^ a - 1 ∣ 2 ^ b - 1 ↔ a ∣ b := by
  constructor
  · intro h
    have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 a b
    rw [Nat.gcd_eq_left h] at hg
    have h1 : 2 ^ a = 2 ^ Nat.gcd a b := by
      have := Nat.one_le_two_pow (n := a)
      have := Nat.one_le_two_pow (n := Nat.gcd a b)
      omega
    have h2 : a = Nat.gcd a b := Nat.pow_right_injective (le_refl 2) h1
    rw [h2]
    exact Nat.gcd_dvd_right a b
  · intro h
    have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 a b
    rw [Nat.gcd_eq_left h] at hg
    rw [← hg]
    exact Nat.gcd_dvd_right _ _

lemma k_le (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  omega

lemma four_mul_dvd_iff (e : ℕ) : 4 * e ∣ 2 ^ e ↔ ∃ k : ℕ, 1 < k ∧ e = 2 ^ k := by
  constructor
  · intro h
    have he : e ∣ 2 ^ e := dvd_trans (dvd_mul_left e 4) h
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
    have h4 : 2 ^ (j + 2) ∣ 2 ^ (2 ^ j) := by
      have : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
      rw [this]
      exact h
    have hle := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
    refine ⟨j, ?_, rfl⟩
    by_contra hj
    interval_cases j <;> simp at hle
  · rintro ⟨k, hk, rfl⟩
    have : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
    rw [this]
    exact Nat.pow_dvd_pow 2 (k_le k hk)

private theorem powers_and_odd :
    (∀ e : ℕ, ((2 ^ e) ^ 2 - 1 ∣ 2 ^ (2 ^ e) - 1 ∧
      (2 ^ e) ^ 4 - 1 ∣ 2 ^ (2 ^ e) - 1) ↔ ∃ k : ℕ, 1 < k ∧ e = 2 ^ k) ∧
      ∀ m : ℕ, Odd m → ¬ ((m ^ 4 - 1) ∣ 2 ^ m - 1) := by
  refine ⟨fun e => ?_, fun m hm => ?_⟩
  · have e2 : (2 ^ e) ^ 2 = 2 ^ (2 * e) := by rw [← pow_mul, mul_comm]
    have e4 : (2 ^ e) ^ 4 = 2 ^ (4 * e) := by rw [← pow_mul, mul_comm]
    rw [e2, e4, two_pow_sub_one_dvd_iff, two_pow_sub_one_dvd_iff, ← four_mul_dvd_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨dvd_trans ⟨2, by ring⟩ h, h⟩
  · intro h
    have hm1 : 1 ≤ m := by obtain ⟨c, rfl⟩ := hm; omega
    have hodd : Odd (2 ^ m - 1) := by
      have := Nat.one_le_two_pow (n := m)
      have h2 : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      obtain ⟨c, hc⟩ := h2
      exact ⟨c - 1, by omega⟩
    rcases Nat.eq_or_lt_of_le hm1 with h1 | h1
    · subst h1
      simp at h
    · have hev : Even (m ^ 4 - 1) := by
        have ho4 : Odd (m ^ 4) := hm.pow
        have : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ (by omega)
        obtain ⟨c, hc⟩ := ho4
        exact ⟨c, by omega⟩
      have h2 : 2 ∣ 2 ^ m - 1 := dvd_trans (even_iff_two_dvd.mp hev) h
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

private theorem difference_of_squares (m : ℕ) (hm : 0 < m) :
    m^4-1 = (m^2-1)*(m^2+1) := by
  have h2 : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
  have h4 : 1 ≤ m^4 := Nat.one_le_pow _ _ hm
  zify [h2,h4]
  ring

/-- Positive multiples of four with squarefree m⁴−1. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p k c : ℕ, p.Prime → 0 < k → m - 1 = p ^ k * c → 7 < c) →
    Squarefree (m ^ 4 - 1) →
    ¬ (∀ p ∈ (m ^ 4 - 1).primeFactors,
      p ^ ((m ^ 4 - 1).factorization p) ∣ 2 ^ Nat.gcd m (p - 1) - 1)

/-- The repeated-prime case must admit a base-2 Wieferich prime. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p k c : ℕ, p.Prime → 0 < k → m - 1 = p ^ k * c → 7 < c) →
    (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m ^ 4 - 1 ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1) →
    ¬ (∀ p ∈ (m ^ 4 - 1).primeFactors,
      p ^ ((m ^ 4 - 1).factorization p) ∣ 2 ^ Nat.gcd m (p - 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260406.main := by
  intro h1 h2
  ext n
  change (1 < n ∧ (n - 1) ^ 2 - 1 ∣ 2 ^ (n - 1) - 1 ∧
      (n - 1) ^ 4 - 1 ∣ 2 ^ (n - 1) - 1) ↔
    (∃ k : ℕ, 1 < k ∧ n = 2 ^ 2 ^ k + 1)
  constructor
  · rintro ⟨hn,hd2,hd4⟩
    let m := n-1
    change m^2-1 ∣ 2^m-1 at hd2
    change m^4-1 ∣ 2^m-1 at hd4
    have hm : 0 < m := by dsimp [m]; omega
    by_cases hh : ∃ e : ℕ, m=2^e
    · obtain ⟨e,he⟩ := hh
      rw [he] at hd2 hd4
      obtain ⟨k,hk,hke⟩ := (powers_and_odd.1 e).mp ⟨hd2,hd4⟩
      refine ⟨k,hk,?_⟩
      rw [hke] at he
      dsimp [m] at he
      omega
    · rcases Nat.even_or_odd m with he | ho
      · have hd : m^2+1 ∣ 2^m-1 :=
          (dvd_mul_left (m^2+1) (m^2-1)).trans (difference_of_squares m hm ▸ hd4)
        have hnine := exclusion_nine m hm he hd4
        have hm' : 1 < m := by obtain ⟨a,ha⟩ := he; omega
        have hfour := four_dvd_of_square_add_one_dvd m he hd
        have hlocal := (prime_power_criterion m hm' he).mp hd4
        have hpred : ∀ p k c : ℕ, p.Prime → 0 < k → m-1=p^k*c → 7<c := by
          intro p k c hp hk hf
          by_contra! hc
          exact hh ⟨4, small_predecessor_cofactor m p k c hm hfour hp hk hf hc hd4⟩
        by_cases hsq : Squarefree (m^4-1)
        · exact (h1 m hm hfour hh hnine.1 hnine.2 hpred hsq hlocal).elim
        · rw [Nat.squarefree_iff_prime_squarefree] at hsq
          push Not at hsq
          obtain ⟨p,hp,hpsq⟩ := hsq
          have hpsq' : p^2 ∣ m^4-1 := by simpa only [pow_two] using hpsq
          have hw := (fermat_lift_of_intersection m p 2 hm he hp (by decide) hd4 hpsq').trans
            (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (Nat.gcd_dvd_right m (p-1)))
          exact (h2 m hm hfour hh hnine.1 hnine.2 hpred ⟨p,hp,hpsq',hw⟩ hlocal).elim
      · exact (powers_and_odd.2 m ho hd4).elim
  · rintro ⟨k,hk,rfl⟩
    refine ⟨by have := Nat.one_le_two_pow (n := 2^k); omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    exact (powers_and_odd.1 (2^k)).mpr ⟨k,hk,rfl⟩

end OMA.R_oeis_a260406_R2
