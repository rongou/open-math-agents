import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1

/-!
With 53 as the sole repeated odd prime, the binary shift cannot supply it.
If that shift were divisible by 53, it would also be divisible by 1613.
The simple shifts of 1613 and 5 would then both supply 3.

The same obstruction and two of the fixed core edges exclude 24 binary
indices. The remaining 53-adic supply comes entirely from simple shifts.
Either one of them supplies a square, or at least 31 distinct shifts
other than 211 supply a single copy.
This complements @ryouiki's branch search in #81915 and the core
observations of @defvs in #332413.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1_H2_R2

open Finset
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts five_dvd_two_pow_add_one prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem odd_binary_transfer {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a/2) :
    2^(2*d)+1 ∣ 2^a+1 := by
  have ho : Odd (a/2) := by rw [Nat.odd_iff]; omega
  obtain ⟨c,hc⟩ := hd
  have hc' := (Nat.odd_mul.mp (hc ▸ ho)).2
  have he : (2*d)*c = a := by rw [mul_assoc, ← hc]; omega
  simpa only [one_pow, ← pow_mul, he] using hc'.nat_add_dvd_pow_add_pow ((2:ℕ)^(2*d)) 1

private theorem binary_53_residue {a : ℕ} (hd : 53 ∣ 2^a+1) : a % 52 = 26 := by
  have he : (2 : ZMod 53)^a+1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2^a+1) 53).2 hd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have h52 : (2 : ZMod 53)^52=1 := by decide +kernel
  rw [← Nat.div_add_mod a 52, pow_add, pow_mul, h52, one_pow, one_mul] at he
  have certify : ∀ r : Fin 52, (2 : ZMod 53)^r.val+1=0 → r.val=26 := by decide +kernel
  exact certify ⟨a%52,Nat.mod_lt _ (by decide)⟩ he

private theorem binary_rules {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+53^e)*∏ q ∈ P, (q+1) = 2^(a+1)*53^e*∏ q ∈ P, q)
    (ha : a % 4 = 2) (h13 : 13 ∈ P) (h3301 : 3301 ∈ P) :
    ¬ 53 ∣ 2^a+1 ∧ ∀ d ∈ ([3,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,127,139] : List ℕ),
      ¬ d ∣ a / 2 := by
  obtain ⟨_, seed, unique, noseed, _, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (show Nat.Prime 53 by decide)) E
  have oneSeed {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h53 : q ≠ 53)
      (hd : q ∣ 2^a+1) : q ∈ P := seed q hp h2 (by simpa using h53) hd
  have h5seed := five_dvd_two_pow_add_one ha
  have h5 := oneSeed (by decide : (5:ℕ).Prime) (by decide) (by decide) h5seed
  have no5 {p : ℕ} (hp : p ∈ P) : ¬ 5 ∣ p+1 :=
    noseed 5 (by decide) (by decide) (by decide) h5seed p hp
  have no3 {p : ℕ} (hp : p ∈ P) (hp5 : p ≠ 5) (hd : 3 ∣ p+1) : False :=
    hp5 (unique 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide))
  have no13Seed : ¬ 13 ∣ 2^a+1 := fun hd =>
    noseed 13 (by decide) (by decide) (by decide) hd 3301 h3301 (by decide)
  have no7shift {p : ℕ} (hp : p ∈ P) (hp13 : p ≠ 13) (hd : 7 ∣ p+1) : False :=
    hp13 (unique 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide))
  have exclude {d p : ℕ} (hdiv : d ∣ a/2) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53)
      (hp5 : p ≠ 5) (h3 : 3 ∣ p+1) (hcert : p ∣ 2^(2*d)+1) : False :=
    no3 (oneSeed hp hp2 hp53 (hcert.trans (odd_binary_transfer ha hdiv))) hp5 h3
  constructor
  · intro hd
    have hres := binary_53_residue hd
    have h61 : 1613 ∣ 2^a+1 := by
      have H := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=26) hres
      exact (by decide : 1613 ∣ 2^26+1).trans
        (by simpa only [Nat.add_comm 1] using H)
    exact no3 (oneSeed (by norm_num : (1613:ℕ).Prime) (by decide) (by decide) h61)
      (by decide) (by decide)
  · intro d hd hdiv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no13Seed ((by decide : 13 ∣ 2^(2*3)+1).trans (odd_binary_transfer ha hdiv))
    · have hp := oneSeed (by norm_num : (2113:ℕ).Prime) (by decide) (by decide)
        ((by decide : 2113 ∣ 2^(2*11)+1).trans (odd_binary_transfer ha hdiv))
      exact no7shift hp (by decide) (by decide)
    · exact exclude hdiv (by norm_num : (1613:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact exclude hdiv (by norm_num : (137:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · have hp := oneSeed (by norm_num : (229:ℕ).Prime) (by decide) (by decide)
        ((by decide : 229 ∣ 2^(2*19)+1).trans (odd_binary_transfer ha hdiv))
      exact no5 hp (by decide)
    · exact exclude hdiv (by norm_num : (1013:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (8681:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (149:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (10169:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (173:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (3761:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (1181:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (1709:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (269:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (569:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (293:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (317:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (389:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (809:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (41201:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (857:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (5669:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (509:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)
    · exact exclude hdiv (by norm_num : (557:ℕ).Prime) (by decide) (by decide)
        (by decide) (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          reduce_mod_char)

private theorem supply_ledger {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hout : 53 ∉ P) (he : 0 < e)
    (E : (2^a+1)*(1+53^e)*∏ q ∈ P, (q+1) = 2^(a+1)*53^e*∏ q ∈ P, q)
    (hseed : ¬ 53 ∣ 2^a+1) :
    e = ∑ q ∈ P, (q+1).factorization 53 := by
  have hp53 : (53 : ℕ).Prime := by decide
  have hre : ¬ 53 ∣ 1+53^e := by
    intro hd
    have hpw := dvd_pow_self 53 he.ne'
    exact hp53.not_dvd_one (by simpa using Nat.dvd_sub hd hpw)
  have hPz : (∏ q ∈ P, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hP q hq).1.ne_zero
  have hWz : (∏ q ∈ P, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hPval : (∏ q ∈ P, q).factorization 53 = 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hP q hq).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro q hq
    have hne : q ≠ 53 := fun h => hout (h ▸ hq)
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp53 (hP q hq).1).mp h).symm)
  have hTwo : ((2:ℕ)^(a+1)).factorization 53 = 0 := by
    simp [Nat.prime_two.factorization_pow]
  have H := congrArg (fun x : ℕ => x.factorization 53) E
  simp only [Nat.factorization_mul (show (2:ℕ)^a+1 ≠ 0 by positivity)
          (show 1+(53:ℕ)^e ≠ 0 by positivity),
    Nat.factorization_mul (show ((2:ℕ)^a+1)*(1+53^e) ≠ 0 by positivity) hWz,
    Nat.factorization_mul (show (2:ℕ)^(a+1) ≠ 0 by positivity)
      (show (53:ℕ)^e ≠ 0 by positivity),
    Nat.factorization_mul (show ((2:ℕ)^(a+1))*53^e ≠ 0 by positivity) hPz,
    Finsupp.add_apply, hTwo, Nat.factorization_pow_self hp53,
    Nat.factorization_eq_zero_of_not_dvd hseed, Nat.factorization_eq_zero_of_not_dvd hre,
    hPval, zero_add, add_zero] at H
  rw [Nat.factorization_prod_apply (fun q _ => by omega)] at H
  exact H.symm

private theorem many_single_suppliers {P : Finset ℕ} {e : ℕ} (h211 : 211 ∈ P)
    (hE : e = ∑ q ∈ P, (q+1).factorization 53)
    (hsingle : ∀ q ∈ P, ¬ 53^2 ∣ q+1) :
    e = 1 + ((P.erase 211).filter (fun q => 53 ∣ q+1)).card := by
  classical
  have he211 : (211+1 : ℕ).factorization 53 = 1 := by decide +kernel
  rw [← Finset.add_sum_erase P (fun q : ℕ => (q+1).factorization 53) h211, he211] at hE
  rw [hE, Finset.card_eq_sum_ones, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hd : 53 ∣ q+1
  · rw [if_pos hd]
    have hge := mt (((show (53:ℕ).Prime by decide).pow_dvd_iff_le_factorization
      (by omega : q+1 ≠ 0)).2) (hsingle q (Finset.mem_of_mem_erase hq))
    have hpos := (show (53:ℕ).Prime by decide).factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
    omega
  · rw [if_neg hd, Nat.factorization_eq_zero_of_not_dvd hd]

private theorem exponent_ge32 {n : ℕ} (hn : n ≠ 0) (h53 : 53^2 ∣ n)
    (he : n.factorization 53 % 32 = 0) : 32 ≤ n.factorization 53 := by
  have h2 := (show (53:ℕ).Prime by decide).pow_dvd_iff_le_factorization hn |>.mp h53
  omega

private theorem donor_residue {e d : ℕ} (he : e % 32 = 0) (hd : e = 1+d) :
    d % 32 = 31 ∧ 31 ≤ d := by omega

/-- One simple prime supplies two or more copies of 53. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 3391 ∣ n →
    (∃ C ∈ ([{7, 13, 127, 211, 421, 3301, 8191, 16381}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → ¬ 53 ∣ 2^padicValNat 2 n+1 →
    (∀ d ∈ ([3,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,127,139] : List ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 53 ∧ 53^2 ∣ p+1) →
    padicValNat 2 n ≤ A

/-- All the remaining copies must come from distinct simple shifts. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 3391 ∣ n →
    (∃ C ∈ ([{7, 13, 127, 211, 421, 3301, 8191, 16381}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → ¬ 53 ∣ 2^padicValNat 2 n+1 →
    (∀ d ∈ ([3,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,127,139] : List ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 53 → ¬ 53^2 ∣ p+1) →
    (let D := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 211 ∧ 53 ∣ p+1)
     n.factorization 53 = 1+D.card ∧ D.card % 32 = 31 ∧ 31 ≤ D.card) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS he h20 h28 ha hK h3391 hcores
  obtain ⟨C,hC,hcore⟩ := hcores
  have hCeq : C = ({7,13,127,211,421,3301,8191,16381} : Finset ℕ) := by simpa using hC
  subst C
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({53} : Finset ℕ))
  have h53p : (53:ℕ).Prime := by decide
  obtain ⟨h53n,hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨h53p,h53n,hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hout : 53 ∉ P := by simp [P]
  have mem {q : ℕ} (hp : q.Prime) (hd : q ∣ n) (h2 : q ≠ 2) (h53 : q ≠ 53) : q ∈ P := by
    simp [P, Nat.mem_primeFactors, hp, hd, hn.2.ne', h2, h53]
  have h13 := mem (by decide : (13:ℕ).Prime) (hcore _ (by decide)) (by decide) (by decide)
  have h211 := mem (by norm_num : (211:ℕ).Prime) (hcore _ (by decide)) (by decide) (by decide)
  have h3301 := mem (by norm_num : (3301:ℕ).Prime) (hcore _ (by decide)) (by decide) (by decide)
  obtain ⟨hseed,hsieve⟩ := binary_rules hP E ha h13 h3301
  have hc : ∃ C ∈ ([{7, 13, 127, 211, 421, 3301, 8191, 16381}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n := ⟨_, by simp, hcore⟩
  by_cases large : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 53 ∧ 53^2 ∣ p+1
  · exact Nat.le_trans (hA n hn hS he h20 h28 ha hK h3391 hc hseed hsieve large)
      (Nat.le_max_left _ _)
  · have hsingle (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp53 : p ≠ 53) :
        ¬ 53^2 ∣ p+1 := fun h => large ⟨p,hp,hp2,hp53,h⟩
    have h32 := exponent_ge32 hn.2.ne' ((hS 53).mpr rfl).2.2 he
    have hpos : 0 < n.factorization 53 := (by decide : 0 < 32).trans_le h32
    have hledger := supply_ledger hP hout hpos E hseed
    have hsingle' (q : ℕ) (hq : q ∈ P) : ¬ 53^2 ∣ q+1 := by
      simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton] at hq
      exact hsingle q hq.1.2 hq.1.1 hq.2
    have hcount := many_single_suppliers h211 hledger hsingle'
    let D := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 211 ∧ 53 ∣ p+1)
    have hD : (P.erase 211).filter (fun q => 53 ∣ q+1) = D := by
      ext p
      simp only [P,D,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
      tauto
    rw [hD] at hcount
    exact Nat.le_trans (hB n hn hS he h20 h28 ha hK h3391 hc hseed hsieve hsingle
      ⟨hcount,donor_residue he hcount⟩)
      (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1_H2_R2
