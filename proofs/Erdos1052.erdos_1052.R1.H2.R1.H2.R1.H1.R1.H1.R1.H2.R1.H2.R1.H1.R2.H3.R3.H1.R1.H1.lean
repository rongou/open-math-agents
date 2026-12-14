import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3_H1_R1

/-!
For e = v₆₅₅₃₇(n), the residues 1 mod 2, 2 mod 4, 4 mod 8 and
8 mod 16 respectively force the forbidden small primes 11, 8681, 17
and 257 in the 65537-component's unitary divisor sum. The independent
cardinality estimate uses the single factor of the rational product
indexed by 65537. The component-divisor argument is adapted from the
merged parent reduction.
-/

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

private theorem odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
private theorem component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3_H1_R1.H1 := by
  intro n S hn mod32 hS hsize hlarge hrat gap
  have n0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have e2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have n2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by rw [e2]; omega)
  have F : Nat.Prime 65537 := by norm_num
  have src : 65537 ∣ n := component_divisor hn Nat.prime_two n2 (by decide)
    ((by decide : 65537 ∣ 2^16+1).trans (odd_multiple_factor (by rwa [e2])))
  let e := n.factorization 65537
  have ep : 0 < e := F.factorization_pos_of_dvd n0 src
  have forbid (q : ℕ) (pq : q.Prime) (q2 : q≠2) (small : q<25000)
      (unknown : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)) :
      ¬ q ∣ n := by
    intro qn
    have vs : ¬q^2 ∣ n := fun h => (not_lt_of_ge (hlarge q ((hS q).mpr ⟨pq,q2,h⟩))) small
    exact unknown (gap q pq qn vs (by omega))
  have exclude (q d : ℕ) (cop : q.Coprime 2) (no : ¬q ∣ n)
      (fac : q ∣ 65537^d+1) : e%(2*d) ≠ d := by
    intro phase
    exact no (component_divisor hn F src cop (fac.trans (odd_multiple_factor phase)))
  have h₁ := exclude 11 1 (by decide) (forbid 11 (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h₂ := exclude 8681 2 (by decide) (forbid 8681 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  have h₄ := exclude 17 4 (by decide) (forbid 17 (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h₈ := exclude 257 8 (by decide) (forbid 257 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  have ed : 16 ∣ e := by omega
  have fS : 65537 ∈ S := (hS _).mpr ⟨F,by decide,(F.pow_dvd_iff_le_factorization n0).mpr (by change 2 ≤ e; omega)⟩
  refine ⟨fS,ed,?_⟩
  let t (z : ℕ) := ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))
  have one {z} (hz : z∈S) : 1 ≤ t z := by
    have bound : (S.card:ℚ)+3 ≤ (z:ℚ) := by exact_mod_cast hsize z hz
    dsimp [t]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have sing : t 65537 ≤ ∏ z ∈ S,t z := by
    have sub : ({65537}:Finset ℕ) ⊆ S := by simpa using fS
    simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_one_le sub
      (fun z hz => (by norm_num : (0:ℚ)≤1).trans (one (sub hz))) (fun z hz _ => one hz)
  have bound : (S.card:ℚ)+3 ≤ (65537:ℚ) := by exact_mod_cast hsize 65537 fS
  have rat := sing.trans hrat
  change (65537+1:ℚ)/(65537-2-(S.card:ℚ)) ≤ 2101/2097 at rat
  rw [div_le_iff₀ (by linarith)] at rat
  have lt : (S.card:ℚ)<122 := by linarith
  have lt' : S.card<122 := by exact_mod_cast lt
  omega
