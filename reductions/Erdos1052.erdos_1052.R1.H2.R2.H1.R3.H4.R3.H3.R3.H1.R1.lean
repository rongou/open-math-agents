import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H3.R3.H1
-- Credit: @pRizz

/-! The unique factor of three comes from the binary seed. The two cases
separate the presence of an odd prime congruent to two modulo three from
the case that forces an even-exponent seed prime congruent to 19 modulo 24. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3 (q_mod8)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    Odd (a) → 3 ∣ n → n.factorization 3 = 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ a + 2 →
    (3 ≤ a →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      a + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    (a%6=1 ∨ a%6=5) →
    (∃ q∈n.primeFactors, q≠2 ∧ q%3=2 ∧ 2≤n.factorization q ∧ Even (n.factorization q)) →
    (a%6=5 → ∃ q∈(2^a+1).primeFactors, q%3=2 ∧ 2≤n.factorization q ∧
      Even (n.factorization q)) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    Odd (a) → 3 ∣ n → n.factorization 3 = 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ a + 2 →
    (3 ≤ a →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      a + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    3≤a → a%6=1 →
    (∀ q∈n.primeFactors, q≠2 → q%3≠2) →
    (∃ q∈(2^a+1).primeFactors, q%24=19 ∧ 2≤n.factorization q ∧ Even (n.factorization q)) →
    a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3.H1 := by
  intro repeatCase otherCase
  classical

  have pow_cycle {x m k a : ℕ} (hcycle : x^k % m = 1) (hm : 1 < m) :
      x^a % m = x^(a%k) % m := by
    have hpow : ((x^k)^(a/k))%m = 1 := by
      rw [Nat.pow_mod, hcycle, one_pow, Nat.mod_eq_of_lt hm]
    calc
      x^a % m = x^(a%k+k*(a/k)) % m := by rw [Nat.mod_add_div]
      _ = x^(a%k) % m := by rw [pow_add,pow_mul,Nat.mul_mod,hpow,mul_one,Nat.mod_mod]

  have odd_power_mod {x m r a : ℕ} (hx : x%m = r) (hr : r^2%m = 1) (hm : 1 < m)
      (ha : Odd a) : x^a %m = r := by
    have hcycle : x^2%m = 1 := by rw [Nat.pow_mod,hx,hr]
    have ha2 : a%2 = 1 := by obtain ⟨j,hj⟩ := ha; omega
    rw [pow_cycle (a := a) hcycle hm,ha2,pow_one,hx]

  have seed_mod_nine (a : ℕ) (ha : Odd a) :
      (a%6 = 1 ∧ (2^a+1)%9 = 3) ∨
      (a%6 = 3 ∧ (2^a+1)%9 = 0) ∨
      (a%6 = 5 ∧ (2^a+1)%9 = 6) := by
    have hmod : (2^a+1)%9 = (2^(a%6)+1)%9 := by
      rw [Nat.add_mod, pow_cycle (x := 2) (m := 9) (k := 6) (a := a) (by decide) (by decide)]
      exact (Nat.add_mod _ _ _).symm
    have hc : a%6 = 1 ∨ a%6 = 3 ∨ a%6 = 5 := by
      obtain ⟨j,hj⟩ := ha
      omega
    rcases hc with h | h | h
    · exact Or.inl ⟨h,by rw [hmod,h]; decide⟩
    · exact Or.inr (Or.inl ⟨h,by rw [hmod,h]; decide⟩)
    · exact Or.inr (Or.inr ⟨h,by rw [hmod,h]; decide⟩)

  have prod_mod_one {m : ℕ} (hm : 1 < m) (T : Finset ℕ) (f : ℕ→ℕ)
      (h : ∀ r ∈ T, f r %m = 1) : (∏ r ∈ T, f r)%m = 1 := by
    induction T using Finset.induction_on with
    | empty => simp [Nat.mod_eq_of_lt hm]
    | insert r U hr ih =>
        rw [Finset.prod_insert hr, Nat.mul_mod, h r (Finset.mem_insert_self r U),
          ih (fun q hq => h q (Finset.mem_insert_of_mem hq)), one_mul, Nat.mod_eq_of_lt hm]

  have exists_odd_negative_factor {m : ℕ} (hm : m%3 = 2)
      (heven : Even (m.factorization 2)) :
      ∃ r ∈ m.primeFactors, r≠2 ∧ r%3 = 2 := by
    by_contra! h
    have hn : m≠0 := by omega
    have hprod := prod_mod_one (m := 3) (by decide) m.primeFactors
      (fun r => r^m.factorization r) (by
        intro r hr
        by_cases hr2 : r = 2
        · subst r
          obtain ⟨k,hk⟩ := heven
          have he : m.factorization 2 = 2*k := by omega
          rw [he, pow_mul, Nat.pow_mod, show (2:ℕ)^2%3=1 by decide, one_pow]
          decide
        · have rnot0 : r%3≠0 := by
            intro heq
            have hd := (Nat.dvd_iff_mod_eq_zero.mpr heq).trans (Nat.dvd_of_mem_primeFactors hr)
            have hz := Nat.dvd_iff_mod_eq_zero.mp hd
            omega
          have rnot2 := h r hr hr2
          have rmod : r%3 = 1 := by omega
          rw [Nat.pow_mod,rmod,one_pow]
          decide)
    rw [← Nat.prod_primeFactors_pow_factorization hn] at hprod
    omega

  have seed_three_residue_factor {m : ℕ} (hm : m%8 = 3)
      (hfac : ∀ r∈m.primeFactors, r%8 = 1 ∨ r%8 = 3) :
      ∃ r∈m.primeFactors, r%8 = 3 ∧ Odd (m.factorization r) := by
    by_contra! h
    have hn : m≠0 := by omega
    have hprod := prod_mod_one (m := 8) (by decide) m.primeFactors
      (fun r => r^m.factorization r) (by
        intro r hr
        rcases hfac r hr with h1 | h3
        · rw [Nat.pow_mod,h1,one_pow]
          decide
        · have he : Even (m.factorization r) := Nat.not_odd_iff_even.mp (h r hr h3)
          obtain ⟨k,hk⟩ := he
          have hk' : m.factorization r = 2*k := by omega
          rw [hk',pow_mul,Nat.pow_mod]
          have hz : (r^2)%8 = 1 := by rw [Nat.pow_mod,h3]
          rw [hz,one_pow]
          decide)
    rw [← Nat.prod_primeFactors_pow_factorization hn] at hprod
    omega

  let component (n q : ℕ) : ℕ := 1+q^n.factorization q

  have support_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : Odd (n.factorization 2)) : 2 ∈ n.primeFactors := by
    have ha1 : 1 ≤ n.factorization 2 := by obtain ⟨k,hk⟩ := ha; omega
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr ha1,hn.2.ne'⟩

  have valuation_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      ∑ q ∈ n.primeFactors, (component n q).factorization 3 = n.factorization 3 := by
    have h := congrArg (fun t : ℕ => t.factorization 3) (prod_eq_two_mul hn)
    change (∏ q ∈ n.primeFactors, component n q).factorization 3 = (2*n).factorization 3 at h
    rw [Nat.factorization_prod_apply (fun _ _ => by simp [component]),
      Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne', Finsupp.add_apply] at h
    have htwo := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3:ℕ)∣2)
    simpa only [htwo, zero_add] using h

  have seed_only_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : Odd (n.factorization 2)) (h3 : n.factorization 3 = 1) :
      let a := n.factorization 2
      (3 ∣ 2^a+1) ∧ (¬9 ∣ 2^a+1) ∧
        ∀ q ∈ n.primeFactors, q≠2 → ¬3 ∣ component n q := by
    dsimp
    have hd3 : 3 ∣ 2^n.factorization 2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rcases seed_mod_nine _ ha with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> omega
    have hseed : 3 ∣ component n 2 := by simpa only [component, add_comm] using hd3
    have hsupp := support_two hn ha
    have hsum := valuation_three hn
    rw [h3] at hsum
    have hpos := Nat.prime_three.factorization_pos_of_dvd (by simp [component]) hseed
    have hle := Finset.single_le_sum (fun i _ => Nat.zero_le ((component n i).factorization 3)) hsupp
    have hseed3 : (component n 2).factorization 3 = 1 := by omega
    refine ⟨hd3, ?_, ?_⟩
    · intro hd
      have hd' : 3^2 ∣ component n 2 := by simpa only [component,add_comm,show (3:ℕ)^2=9 by decide] using hd
      have hv := (Nat.prime_three.pow_dvd_iff_le_factorization (by simp [component])).mp hd'
      omega
    · intro q hq hq2 hd
      have hqp := Nat.prime_three.factorization_pos_of_dvd (by simp [component]) hd
      have hsub : ({2,q} : Finset ℕ) ⊆ n.primeFactors := by
        intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hsupp
        · exact hq
      have hpair := Finset.sum_le_sum_of_subset (f := fun i => (component n i).factorization 3) hsub
      rw [Finset.sum_insert (by simpa using Ne.symm hq2),Finset.sum_singleton,hsum] at hpair
      omega

  have negative_exp_even {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : Odd (n.factorization 2)) (h3 : n.factorization 3 = 1)
      (hq : q∈n.primeFactors) (hq2 : q≠2) (hmod : q%3 = 2) :
      2 ≤ n.factorization q ∧ Even (n.factorization q) := by
    have he : Even (n.factorization q) := by
      by_contra hno
      have hod := Nat.not_even_iff_odd.mp hno
      have hp := odd_power_mod hmod (by decide : 2^2%3 = 1) (by decide) hod
      apply (seed_only_three hn ha h3).2.2 q hq hq2
      rw [Nat.dvd_iff_mod_eq_zero]
      change (1+q^n.factorization q)%3=0
      rw [Nat.add_mod,hp]
    have hp := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨k,hk⟩ := he
    exact ⟨by omega,⟨k,hk⟩⟩

  have supplier_support {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (hq : q∈n.primeFactors) (hr : r∈(component n q).primeFactors) (hr2 : r≠2) :
      r∈n.primeFactors := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hd : r∣2*n := by
      rw [← prod_eq_two_mul hn]
      exact (Nat.dvd_of_mem_primeFactors hr).trans (Finset.dvd_prod_of_mem _ hq)
    have hrn := (hp.dvd_mul.mp hd).resolve_left
      (fun h => hr2 (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
    exact Nat.mem_primeFactors.mpr ⟨hp,hrn,hn.2.ne'⟩

  have support_even_of_mod8_three {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (hq : q∈n.primeFactors) (hq8 : q%8 = 3) (hq3 : q≠3)
      (noNegative : ∀ r∈n.primeFactors, r≠2 → r%3≠2) : Even (n.factorization q) := by
    by_contra hno
    have hodd := Nat.not_even_iff_odd.mp hno
    have hq2 : q≠2 := by omega
    have hqMod : q%3 = 1 := by
      have hqzero : q%3≠0 := by
        intro heq
        have := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp
          (Nat.dvd_iff_mod_eq_zero.mpr heq)
        omega
      have := noNegative q hq hq2
      omega
    have hpow3 : q^n.factorization q%3 = 1 := by rw [Nat.pow_mod,hqMod,one_pow]; decide
    have hpow8 := odd_power_mod hq8 (by decide : 3^2%8 = 1) (by decide) hodd
    have hm3 : component n q%3=2 := by
      change (1+q^n.factorization q)%3=2
      rw [Nat.add_mod,hpow3]
    have hm8 : component n q%8=4 := by
      change (1+q^n.factorization q)%8=4
      rw [Nat.add_mod,hpow8]
    have hm4 : 2^2 ∣ component n q := by rw [Nat.dvd_iff_mod_eq_zero]; change component n q%4 = 0; omega
    have hmnot8 : ¬2^3 ∣ component n q := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change component n q%8≠0
      omega
    have hfac : (component n q).factorization 2 = 2 := by
      have hl := (Nat.prime_two.pow_dvd_iff_le_factorization
        (by simp [component] : component n q ≠ 0)).mp hm4
      have hu := mt (Nat.prime_two.pow_dvd_iff_le_factorization
        (by simp [component] : component n q ≠ 0)).mpr hmnot8
      omega
    obtain ⟨r,hr,hr2,hr3⟩ := exists_odd_negative_factor hm3 (by rw [hfac]; decide)
    exact noNegative r (supplier_support hn hq hr hr2) hr2 hr3

  have seed_structure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a : ℕ)
      (haEq : a = n.factorization 2) (ha : Odd a) (h3 : n.factorization 3 = 1)
      (hsub : (2^a+1).primeFactors ⊆ n.primeFactors.erase 2) :
      (a%6 = 1 ∨ a%6 = 5) ∧
      (a%6 = 5 → ∃ q∈(2^a+1).primeFactors, q%3 = 2 ∧ 2≤n.factorization q ∧ Even (n.factorization q)) ∧
      (3≤a → (∀ r∈n.primeFactors, r≠2 → r%3≠2) →
        ∃ q∈(2^a+1).primeFactors, q%24 = 19 ∧ 2≤n.factorization q ∧ Even (n.factorization q)) := by
    obtain ⟨ht,hnine,_⟩ := seed_only_three hn (haEq ▸ ha) h3
    rw [← haEq] at ht hnine
    let m := (2^a+1)/3
    have hm : m*3 = 2^a+1 := Nat.div_mul_cancel ht
    have hmn : m≠0 := by intro he; rw [he] at hm; omega
    have hmOdd : ¬ 2∣m := by
      intro hd
      have hd' : 2∣2^a+1 := by rw [←hm]; exact hd.trans (dvd_mul_right _ _)
      have ha0 : a≠0 := by obtain ⟨k,hk⟩ := ha; omega
      have hh := Nat.dvd_add_right (c := 1) (dvd_pow_self 2 ha0)
      exact (by decide : ¬(2:ℕ)∣1) (hh.mp hd')
    have hm3 : ¬3∣m := by
      rintro ⟨k,hk⟩
      refine hnine ⟨k,?_⟩
      rw [←hm,hk]
      ring
    have mem_seed (q : ℕ) (hq : q∈m.primeFactors) : q∈(2^a+1).primeFactors := by
      apply (Nat.primeFactors_mono (dvd_mul_right m 3) (mul_ne_zero hmn (by decide))) at hq
      rwa [hm] at hq
    have hres : a%6 = 1 ∨ a%6 = 5 := by
      rcases seed_mod_nine a ha with h | h | h
      · exact Or.inl h.1
      · exact (hnine (Nat.dvd_iff_mod_eq_zero.mpr h.2)).elim
      · exact Or.inr h.1
    refine ⟨hres, ?_, ?_⟩
    · intro h5
      have hs9 : (2^a+1)%9 = 6 := by
        rcases seed_mod_nine a ha with h | h | h <;> omega
      have hmod : m%3 = 2 := by
        have he : (m*3)%9 = 6 := by rw [hm]; exact hs9
        rw [Nat.mul_mod] at he
        omega
      have hf : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hmOdd
      obtain ⟨q,hq,hq2,hq3⟩ := exists_odd_negative_factor hmod (by rw [hf]; decide)
      have hqs := mem_seed q hq
      have hqn := (Finset.mem_erase.mp (hsub hqs)).2
      exact ⟨q,hqs,hq3,negative_exp_even hn (haEq ▸ ha) h3 hqn hq2 hq3⟩
    · intro hlarge noNegative
      have hs8 : (2^a+1)%8 = 1 := by
        have hd := pow_dvd_pow (2:ℕ) hlarge
        have hpow : (2^a)%8 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
        rw [Nat.add_mod,hpow]
      have hmod : m%8 = 3 := by
        have he : (m*3)%8 = 1 := by rw [hm]; exact hs8
        rw [Nat.mul_mod] at he
        omega
      obtain ⟨q,hq,hq8,_⟩ := seed_three_residue_factor hmod (fun q hq =>
        q_mod8 a q ha (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors (mem_seed q hq)))
      have hqs := mem_seed q hq
      have hqn := (Finset.mem_erase.mp (hsub hqs)).2
      have hq3 : q≠3 := by rintro rfl; exact hm3 (Nat.dvd_of_mem_primeFactors hq)
      have hq2 : q≠2 := by omega
      have hqMod : q%3 = 1 := by
        have hno := noNegative q hqn hq2
        have hno' : q%3≠0 := by
          intro heq
          have hd := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp
            (Nat.dvd_iff_mod_eq_zero.mpr heq)
          omega
        omega
      have he := support_even_of_mod8_three hn hqn hq8 hq3 noNegative
      have hpos := (Nat.prime_of_mem_primeFactors hqn).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hqn)
      obtain ⟨k,hk⟩ := he
      exact ⟨q,hqs,by omega,by omega,⟨k,hk⟩⟩

  obtain ⟨A, hA⟩ := repeatCase
  obtain ⟨B, hB⟩ := otherCase
  refine ⟨max 1 (max A B), ?_⟩
  intro n hn hsq hodd h3 hv3 hprod hsub hcard h43 hcount hdvd
  let a := padicValNat 2 n
  have ha : a = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have first : a ≤ max 1 (max A B) ∨ 3 ≤ a := by
    have hone : (1:ℕ) ≤ max 1 (max A B) := le_max_left _ _
    obtain ⟨k,hk⟩ := hodd
    omega
  rcases first with hsmall | hlarge
  · exact hsmall
  obtain ⟨hmod,hfive,hres⟩ := seed_structure hn a ha hodd hv3 hsub
  by_cases neg : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2
  · obtain ⟨q,hq,hq2,hq3⟩ := neg
    have hev := negative_exp_even hn (ha ▸ hodd) hv3 hq hq2 hq3
    exact (hA n hn hsq hodd h3 hv3 hprod hsub hcard h43 hcount hdvd hmod
      ⟨q,hq,hq2,hq3,hev⟩ hfive).trans ((le_max_left A B).trans (le_max_right 1 _))
  · have hno : ∀ q∈n.primeFactors, q≠2 → q%3≠2 :=
      fun q hq hq2 he => neg ⟨q,hq,hq2,he⟩
    have hone : a%6=1 := hmod.resolve_right (fun h5 => by
      obtain ⟨q,hq,hq3,_⟩ := hfive h5
      obtain ⟨hq2,hqn⟩ := Finset.mem_erase.mp (hsub hq)
      exact hno q hqn hq2 hq3)
    exact (hB n hn hsq hodd h3 hv3 hprod hsub hcard h43 hcount hdvd hlarge hone hno
      (hres hlarge hno)).trans ((le_max_right A B).trans (le_max_right 1 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3_H1_R1
