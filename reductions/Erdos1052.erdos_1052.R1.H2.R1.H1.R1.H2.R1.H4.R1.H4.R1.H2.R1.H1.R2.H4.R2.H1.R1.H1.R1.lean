import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H1.R1.H1
-- Credit: @DanielZhangyc


/-!
For each of the two possible valuations, the unknown unitary-perfect number is eliminated
from the remaining task. Each certificate consists of a finite set of primes, bounded by
the fixed component, and a prime whose square divides the resulting supply. Following
strictly decreasing successor edges accounts for every prime in that set exactly once.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1_H1_R1

namespace FixedLayer

theorem reach_of_set {B : ℕ} {T : Finset ℕ}
    (hs : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≤ B ∧
      (p = 5 ∨ p ∣ B ∨ ∃ u ∈ T, p < u ∧ p ∣ u + 1))
    {p : ℕ} (hp : p ∈ T) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ (r = 5 ∨ r ∣ B) ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 17 ∧ v ∣ u + 1) r p := by
  generalize hd : B - p = d
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    obtain ⟨hprime, htwo, hseventeen, _, hcases⟩ := hs p hp
    rcases hcases with heq | hdiv | ⟨u, hu, hlt, hchild⟩
    · exact ⟨p, hprime, htwo, hseventeen, Or.inl heq, Relation.ReflTransGen.refl⟩
    · exact ⟨p, hprime, htwo, hseventeen, Or.inr hdiv, Relation.ReflTransGen.refl⟩
    · have huB := (hs u hu).2.2.2.1
      obtain ⟨r, hr, hr2, hr17, hroot, hpath⟩ := ih (B - u) (by omega) hu rfl
      exact ⟨r, hr, hr2, hr17, hroot, hpath.tail ⟨hprime, htwo, hseventeen, hchild⟩⟩

private theorem simple_of_unique_repeated {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq17 : q ≠ 17) :
    n.factorization q = 1 := by
  exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated
    hn.2.ne' hu).2 q hq hq2 hq17

private theorem odd_prime_dvd_of_two_mul {n q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : q ∣ 2 * n) : q ∣ n := by
  rcases hq.dvd_mul.mp h with hqdiv2 | hqn
  · have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hqdiv2
    have hqeq : q = 2 := le_antisymm hqle hq.two_le
    exact (hq2 hqeq).elim
  · exact hqn

theorem member_from_root {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (five : 5 ∣ n) (Bhit : B ∣ 1 + 17 ^ n.factorization 17)
    (reach : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ (r = 5 ∨ r ∣ B) ∧
      Relation.ReflTransGen (fun u v : ℕ =>
        v.Prime ∧ v ≠ 2 ∧ v ≠ 17 ∧ v ∣ u + 1) r p) :
    p ∈ n.primeFactors ∧ p ≠ 17 ∧ n.factorization p = 1 := by
  obtain ⟨r, hrPrime, hr2, hr17, hrSource, hreach⟩ := reach
  have hsimple (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq17 : q ≠ 17) :
      n.factorization q = 1 := simple_of_unique_repeated hn hu hq hq2 hq17
  have hrootDiv : r ∣ n := by
    rcases hrSource with hr5 | hrB
    · simpa [hr5] using five
    · have h17div : 17 ∣ n :=
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated
          hn.2.ne' hu).1
      have h17mem : 17 ∈ n.primeFactors := by
        apply Nat.mem_primeFactors.mpr
        exact ⟨by norm_num, h17div, hn.2.ne'⟩
      have hterm : 1 + 17 ^ n.factorization 17 ∣ 2 * n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
        exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h17mem
      exact odd_prime_dvd_of_two_mul hrPrime hr2 ((hrB.trans Bhit).trans hterm)
  have hrootMem : r ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨hrPrime, hrootDiv, hn.2.ne'⟩
  have hroot : r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 17 ∧ n.factorization r = 1 :=
    ⟨hrootMem, hr2, hr17, hsimple r hrootMem hr2 hr17⟩
  have hfinal : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 17 ∧ n.factorization p = 1 := by
    induction hreach with
    | refl => exact hroot
    | @tail u v hpath hstep ih =>
      rcases hstep with ⟨hvPrime, hv2, hv17, hvDiv⟩
      rcases ih with ⟨huMem, hu2, hu17, huExp⟩
      have hterm : 1 + u ^ n.factorization u ∣ 2 * n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
        exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) huMem
      have huPlus : 1 + u ∣ 2 * n := by
        simpa [huExp] using hterm
      have hvDiv2 : v ∣ 2 * n := by
        exact hvDiv.trans (by simpa [Nat.add_comm] using huPlus)
      have hvn : v ∣ n := odd_prime_dvd_of_two_mul hvPrime hv2 hvDiv2
      have hvMem : v ∈ n.primeFactors := by
        apply Nat.mem_primeFactors.mpr
        exact ⟨hvPrime, hvn, hn.2.ne'⟩
      exact ⟨hvMem, hv2, hv17, hsimple v hvMem hv2 hv17⟩
  exact ⟨hfinal.1, hfinal.2.2.1, hfinal.2.2.2⟩

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

theorem component_dvd {n B : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : 17 ∈ n.primeFactors) (Bhit : B ∣ 1 + 17 ^ n.factorization 17)
    (ht : ∀ p ∈ T, p ∈ n.primeFactors ∧ p ≠ 17 ∧ n.factorization p = 1) :
    B * (∏ p ∈ T, (p + 1)) ∣ 2 * n := by
  have balance := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at balance
  have hsub : T ⊆ n.primeFactors.erase 17 := fun p hp =>
    Finset.mem_erase.mpr ⟨(ht p hp).2.1, (ht p hp).1⟩
  have hT : (∏ p ∈ T, (p + 1)) = ∏ p ∈ T, (1 + p ^ n.factorization p) :=
    Finset.prod_congr rfl (fun p hp => by rw [(ht p hp).2.2, pow_one, add_comm])
  rw [← balance, ← Finset.mul_prod_erase _ _ hm, hT]
  exact mul_dvd_mul Bhit (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

end FixedLayer

/-- A certificate for the first fixed component consists only of ordinary prime
    successors of the component or of 5. A square in their combined supply
    rules out every candidate at this level. -/
def H1 : Prop :=
  let B : ℕ := 17 ^ 512 + 1
  ∃ (T : Finset ℕ) (c : ℕ), c.Prime ∧ c ≠ 2 ∧ c ≠ 17 ∧ c ≤ B+1 ∧
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≤ B ∧
      (p = 5 ∨ p ∣ B ∨ ∃ u ∈ T, p < u ∧ p ∣ u+1)) ∧
    c^2 ∣ B * ∏ p ∈ T, (p+1)

/-- The independent certificate for the next dyadic component. -/
def H2 : Prop :=
  let B : ℕ := 17 ^ 1024 + 1
  ∃ (T : Finset ℕ) (c : ℕ), c.Prime ∧ c ≠ 2 ∧ c ≠ 17 ∧ c ≤ B+1 ∧
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≤ B ∧
      (p = 5 ∨ p ∣ B ∨ ∃ u ∈ T, p < u ∧ p ∣ u+1)) ∧
    c^2 ∣ B * ∏ p ∈ T, (p+1)

theorem incompatible {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) (five : 5 ∣ n)
    (hit : B ∣ 1 + 17^n.factorization 17)
    (cert : ∃ (T : Finset ℕ) (c : ℕ), c.Prime ∧ c ≠ 2 ∧ c ≠ 17 ∧ c ≤ B+1 ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≤ B ∧
        (p = 5 ∨ p ∣ B ∨ ∃ u ∈ T, p < u ∧ p ∣ u+1)) ∧
      c^2 ∣ B * ∏ p ∈ T, (p+1)) : False := by
  obtain ⟨T,c,prime,c2,c17,_,ht,sq⟩ := cert
  have hz := (hu 17).mpr rfl
  have m17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz.1, (dvd_pow_self 17 (by decide : (2:ℕ) ≠ 0)).trans hz.2.2, hn.2.ne'⟩
  have supply := FixedLayer.component_dvd hn m17 hit
    (fun _ hp => FixedLayer.member_from_root hn hu five hit (FixedLayer.reach_of_set ht hp))
  have odd : Nat.Coprime c 2 := prime.coprime_iff_not_dvd.mpr
    (fun h => c2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
  exact c17 ((hu c).mp ⟨prime,c2,(odd.pow_left 2).dvd_of_dvd_mul_left (sq.trans supply)⟩)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1.H1 := by
  intro h512 h1024
  refine ⟨0, ?_⟩
  intro n t m hn hu e a _ _ _ five he odd cases _
  have hit : 17^(2^t)+1 ∣ 1+17^n.factorization 17 := by
    change n.factorization 17 = 2^t*m at he
    rw [he,pow_mul,add_comm 1]
    simpa using odd.nat_add_dvd_pow_add_pow (17^(2^t)) 1
  exfalso
  rcases cases with rfl | rfl
  · rw [show (2:ℕ)^9 = 512 by decide] at hit
    exact incompatible (B := 17^512+1) hn hu five hit h512
  · rw [show (2:ℕ)^10 = 1024 by decide] at hit
    exact incompatible (B := 17^1024+1) hn hu five hit h1024

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1_H1_R1
