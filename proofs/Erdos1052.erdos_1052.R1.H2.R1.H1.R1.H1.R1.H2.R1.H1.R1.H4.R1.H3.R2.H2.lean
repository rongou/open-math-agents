import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2
import Mathlib.NumberTheory.LucasLehmer

/-!
This proves the exponent-eleven case split of reduction #67624.

For the levels 33, 34 and 35 it adapts the merged intermediate bounds from
VestigeClub's reduction #55554. A mixed binary exponent would force a
Mersenne prime with composite index. The level 37 exclusion comes from
the checked proof of reduction #81498, using a Fermat factor found by
G. B. Gostin and recorded at https://www.fermatsearch.org/factors/faclist.php.
-/

-- Credit: @maxkrut
-- Related work: @adammcarter, @Dugongue, @Rexarrior and @kofls.

namespace E11HighLevelProof

namespace E1052Strip

open scoped BigOperators

theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

end E1052Strip

namespace ElevenLeaves

open Finset

private lemma small_roots : ∀ q : Fin 139, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private lemma regular_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h17 : q ≠ 17)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (a : q ≠ 11) (b : q ≠ 23) (c : q ≠ 47) :
    ((q:ℚ)+1)/(q-1:ℚ) ≤ (70/69:ℚ)^((q+1).factorization 3) := by
  by_cases hbig : 139 ≤ q
  · have hq' : (139:ℚ) ≤ q := by exact_mod_cast hbig
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    calc _ ≤ 70/69 := by apply (div_le_iff₀ (by linarith : (0:ℚ) < q-1)).mpr; linarith
         _ = (70/69:ℚ)^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have h := small_roots ⟨q,by omega⟩ hq h2 h5 h17 h3 hs
    change q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at h
    rcases h with h | h | h | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem three_leaf_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ S, (((q:ℚ)+1)/(q-1:ℚ)) ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
  let t : ℚ := 70/69
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := (((p:ℚ)+1)/(p-1:ℚ))/t
  have hunit : 1 ≤ t := by norm_num [t]
  have hfix : ∀ p ∈ ({11,23,47} : Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [correction,t]
  have hq (q : ℕ) (hq : q ∈ S) : (((q:ℚ)+1)/(q-1:ℚ)) ≤
      t^(v q)*(if q=11 then correction 11 else 1)*(if q=23 then correction 23 else 1)*
        (if q=47 then correction 47 else 1) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q hq
    by_cases a : q=11
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c] using regular_leaf hp h2 h5 h17 h3 hs a b c
  have factor (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 11 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S, t^(v q)) ≤ t^8 := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hunit budget
  have posB (q : ℕ) (h : q ∈ S) : 0 ≤ (((q:ℚ)+1)/(q-1:ℚ)) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bound := Finset.prod_le_prod posB hq
  simp only [prod_mul_distrib] at bound
  have pos (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) : 0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact (zero_le_one.trans (hfix p hp)) | norm_num
  have p11 := pos 11 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, t^(v q) := prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc _ ≤ _ := bound
       _ ≤ t^8*correction 11*correction 23*correction 47 := by gcongr
       _ = _ := by norm_num [t,correction]

end ElevenLeaves

namespace ElevenLeaves

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

theorem twelve_after_strip {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 12 ≤ a := by
  have dn : 8192 ∣ 2^(a+1)*6561*∏ p ∈ Q,p := by
    rw [← E]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 8192 ≠ 0) (by positivity)).mpr dn 2
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h).symm)
  have hz : ∑ q ∈ Q, q.factorization 2 = 0 := sum_eq_zero hq0
  have hu : Nat.factorization 8192 2 = 13 := by decide +kernel
  have hv : Nat.factorization 6561 2 = 0 := by decide +kernel
  rw [hu,Nat.factorization_mul (by positivity) hnp,Nat.factorization_mul (by positivity)
    (by decide),Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    hv,Nat.factorization_prod_apply hnq,hz] at v
  omega

theorem five_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 5 ∈ Q := by
  classical
  by_contra h5
  let β (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else ((p:ℚ)+1)/(p-1:ℚ)
  have eqB (p : ℕ) (hp : p ∈ Q) : β p = ((p:ℚ)+1)/(p-1:ℚ) := by
    simp [β,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1]
  have hb (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1:ℚ) := by
    rw [eqB p hp]
    exact ⟨one_add_le_B (hQ p hp).1.two_le,le_rfl⟩
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩) bk (by decide) E β hb
    (fun _ _ c hc _ _ hbad => False.elim (hbad (eqB c hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound β M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [β])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have bound := three_leaf_bound T (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,fun he => h5 (he ▸ sub h),p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have tB : ∏ q ∈ T, β q ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
    rwa [prod_congr rfl (fun q hq => eqB q (sub hq))]
  have eq : (∏ q ∈ T, β q)*(∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, β q := prod_nonneg (fun q h => by
    have p := hb q (hL (mem_filter.mp h).1)
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans p.1)
  have tpos : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, β q)*(∏ q ∈ M, β q)) ≤
        (1025/1024)*(8192/6561)*(((12/10)*(24/22)*(48/46)*(70/69)^5)*
          ((β 3*β 7*β 31*β 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [β]
  exact (not_lt_of_ge main) upper

theorem five_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P,p) : 5 ∈ P := by
  obtain ⟨s1, _, _, _, _, _, s7, _⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have hF := E1052Strip.forced_fixed s1 s7
  have E' := E1052Strip.strip_eleven hF E
  have lower := twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E'
  have ha : 10 ≤ a := by omega
  apply (sdiff_subset : P \ {7,17,67,83,331,661} ⊆ P)
  apply five_after_strip ha _ E'
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  exact ⟨(hP q hq).1, (hP q hq).2, fun e => h3 (e ▸ hq),
    fun e => hn (by simp [e]), fun e => hn (by simp [e])⟩

theorem five_dvd_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 11) : 5 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  rw [ha] at E
  have h5 := five_in_simple_primes hP h3P E
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h5).1)

end ElevenLeaves

namespace E1052ElevenForced

open Finset

private def cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)

private def weight (q : ℕ) : ℚ :=
  if q=3 then 1 else
  if q=7 then 1 else
  if q=5 then 128/97 else
  if q=19 then 320/291 else
  if q=37 then 304/291 else
  if q=73 then 296/291 else
  if q=23 then 18/17 else
  if q=47 then 36/35 else
  if q=31 then 256/243 else
  if q=61 then 248/243 else
  if q=127 then 96/95 else
  if q=53 then 36/35 else
  if q=71 then 48/47 else
  cap q

private def small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}

private def active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}

private lemma cap_mono {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) : cap r ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : (q:ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

private lemma raw_le_cap {q : ℕ} (hq : 2 ≤ q) : 1+1/(q:ℚ) ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have e : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by field_simp
  unfold cap
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma weight_eq_of_not_small {p : ℕ} (hp : p ∉ small) : weight p=cap p := by
  simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp_all [weight]

private theorem weight_bounds {p : ℕ} (hprime : p.Prime) (h3 : p≠3) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  by_cases hs : p ∈ small
  · simp only [small, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight,cap] at *
  · rw [weight_eq_of_not_small hs]
    exact ⟨raw_le_cap hprime.two_le,le_rfl⟩

private theorem active_closed {c : ℕ} (h : c∈active) :
    (∀ k : Fin 8, (c*k.val-1).Prime → (1+1/(c:ℚ))*weight (c*k.val-1) ≤ weight c) ∧
    2 ≤ 8*c-1 ∧ (1+1/(c:ℚ))*cap (8*c-1) ≤ weight c := by
  simp only [active,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem weight_step {p c : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hc3 : c≠3) (hc7 : c≠7)
    (hd : c ∣ p+1) (hw : weight c ≠ cap c) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have hs : c ∈ small := by
    by_contra h
    exact hw (weight_eq_of_not_small h)
  have ha : c ∈ active := by
    simp only [small,active,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    tauto
  have h := active_closed ha
  obtain ⟨k,hk⟩ := hd
  have eq : p=c*k-1 := by omega
  by_cases hb : k<8
  · have result := h.1 ⟨k,hb⟩
    change (c*k-1).Prime → (1+1/(c:ℚ))*weight (c*k-1) ≤ weight c at result
    rw [←eq] at result
    exact result hp
  · have mul := Nat.mul_le_mul_left c (by omega : 8≤k)
    rw [Nat.mul_comm c 8] at mul
    have d := (weight_bounds hp hp3 hp7).2.trans (cap_mono h.2.1 (by omega : 8*c-1≤p))
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans h.2.2

private def regularRate : ℚ := 95/94

private theorem regular_bound {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
    (h7 : q≠7) (h11:q≠11) (h17:q≠17) (h23:q≠23) (h47:q≠47)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3) :
    weight q ≤ regularRate^((q+1).factorization 3) := by
  by_cases hl : 191≤q
  · have wd := (weight_bounds hq (by omega) h7).2
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    have hu : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
    calc
      weight q ≤ cap 191 := wd.trans (cap_mono (by decide) hl)
      _ ≤ regularRate := by norm_num [cap, regularRate]
      _ = regularRate^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu hv
  · have check : ∀ p : Fin 191, p.val.Prime → p.val≠2 → p.val≠5 →
          p.val≠7 → p.val≠11 → p.val≠17 → p.val≠23 → p.val≠47 →
          3 ∣ p.val+1 → (∀ r ∈ (p.val+1).primeFactors, r=2 ∨ r=3) →
          weight p.val ≤ regularRate^((p.val+1).factorization 3) := by decide +kernel
    exact check ⟨q,by omega⟩ hq h2 h5 h7 h11 h17 h23 h47 h3 hs

private theorem mixed_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q≠2 ∧ q≠7 ∧ q≠11 ∧ q≠17 ∧ 3 ∣ q+1 ∧
        ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S,(q+1).factorization 3 ≤ 7) :
    ∏ q ∈ S, weight q ≤ (128/97:ℚ)*(18/17)*(36/35)*regularRate^4 := by
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := weight p / regularRate
  have hunit : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
  have hfix : ∀ p ∈ ({5,23,47}:Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num [correction,regularRate,weight]
  have hq (q : ℕ) (hq : q∈S) : weight q ≤ regularRate^(v q)*
      (if q=5 then correction 5 else 1)*(if q=23 then correction 23 else 1)*
      (if q=47 then correction 47 else 1) := by
    obtain ⟨pr,h2,h7,h11,h17,h3,hs⟩ := roots q hq
    by_cases a : q=5
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c,v] using regular_bound pr h2 a h7 h11 h17 b c h3 hs
  have factor (p : ℕ) (hp : p ∈ ({5,23,47}:Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 5 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S,regularRate^(v q)) ≤ regularRate^7 := by
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hunit budget
  have pos (p : ℕ) (hp : p∈({5,23,47}:Finset ℕ)) :
      0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact zero_le_one.trans (hfix p hp) | norm_num
  have posWeight (q : ℕ) (h : q ∈ S) : 0 ≤ weight q := by
    obtain ⟨pr,_,h7,_,_,hd,_⟩ := roots q h
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (weight_bounds pr (by omega) h7).1
  have bound := Finset.prod_le_prod posWeight hq
  simp only [prod_mul_distrib] at bound
  have p5 := pos 5 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, regularRate^(v q) :=
    prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc
    _ ≤ _ := bound
    _ ≤ regularRate^7*correction 5*correction 23*correction 47 := by
      gcongr <;> norm_num [regularRate,correction,weight]
    _ = _ := by norm_num [regularRate,correction,weight]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

end E1052ElevenForced

namespace E11CompositeOffset

theorem full_dyadic_order {a s r : ℕ} (rp : r.Prime) (r2 : r≠2)
    (div : 2^s∣a) (source : r∣2^a+1) : 2^(s+1)∣r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  have anti : (-1:ZMod r)≠1 := by
    intro h
    have z : (2:ZMod r)=0 := by linear_combination -h
    have dv : r∣2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using z)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have hz : (2:ZMod r)^a+1=0 := by simpa using (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr source
  have hn := eq_neg_of_add_eq_zero_left hz
  obtain ⟨u,eq⟩:=div
  let x := (2:ZMod r)^u
  have half : x^(2^s) = -1 := by
    change ((2:ZMod r)^u)^(2^s) = -1
    rw [←pow_mul,mul_comm,←eq]; exact hn
  have order : orderOf x=2^(s+1) := orderOf_eq_prime_pow (p:=2) (n:=s)
    (by rw [half]; exact anti) (by rw [pow_succ,pow_mul,half]; norm_num)
  have ne : x≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by decide))] at half
    exact one_ne_zero (neg_eq_zero.mp half.symm)
  exact order ▸ ZMod.orderOf_dvd_card_sub_one ne

end E11CompositeOffset

namespace EvenE11Adapt

namespace BinarySourceComponent

open Finset

theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

open scoped BigOperators

namespace FourGeometricBlocks

theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks

namespace E11ThreeTowerData

private def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

theorem bump_pos (n : ℕ) : 0 < bump n := by
  unfold bump
  positivity

theorem bump_one (n : ℕ) : 1 ≤ bump n := by
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

theorem bump_spec (n : ℕ) : bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  unfold bump
  field_simp

theorem bump_anti {a b : ℕ} (h : a ≤ b) : bump b ≤ bump a := by
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

private def corr (b u : ℕ) : ℚ := bump (b * u) / bump b

theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

theorem corr_bounds {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) :
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

theorem reciprocal (b u : ℕ) :
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  simp [corr, bump, pow_mul]

theorem step_scalar {b u c : ℕ} (hu : 2 ≤ u)
    (hc : 2^(b*u)+1 = (2^b+1)*c) :
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    simpa only [bump_spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end E11ThreeTowerData

namespace E5RemainderLeaves

open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)

private def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)

private def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

end E5RemainderLeaves

namespace E5RemainderLeaves

open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

private def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}

private def j0 : Finset ℕ := ∅
private def j1 : Finset ℕ := {524287}
private def j2 : Finset ℕ := {131071,524287}
private def j3 : Finset ℕ := {8191,131071,524287}
private def j4 : Finset ℕ := {127,8191,131071,524287}
private def d0 : Finset ℕ := {2,3,5,7,11}
private def d1 : Finset ℕ := {2,3,5}
private def d2 : Finset ℕ := {2,3,5,11}
private def d3 : Finset ℕ := {2,3,5,7}
private def d4 : Finset ℕ := {2,3,5,7,11,13}
private def d5 : Finset ℕ := {2,3,11}
private def d6 : Finset ℕ := {2,3}
private def d7 : Finset ℕ := {2,3,7}
private def d8 : Finset ℕ := {2,5,11}
private def d9 : Finset ℕ := {2,5}
private def d10 : Finset ℕ := {2,3,7,11}
private def d11 : Finset ℕ := {3,5,7,11}
private def d12 : Finset ℕ := {2,3,5,7,11,13,17,71,241,379,421}

private def k (x : ℕ) : ℕ → ℕ := fun _ => x

private def Bad (Q K D : Finset ℕ) : Prop := K ⊆ Q → Disjoint Q D → False

private theorem br {Q K D : Finset ℕ} (p : ℕ)
    (hL : Bad Q (insert p K) D) (hR : Bad Q K (insert p D)) : Bad Q K D :=
  fun sub ban => if h : p ∈ Q then hL (insert_subset_iff.mpr ⟨h, sub⟩) ban
    else hR sub (disjoint_insert_right.mpr ⟨h, ban⟩)

private def roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)

private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈smallMersenne := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

end E5RemainderLeaves

namespace E11TwoScalar

open Finset

theorem two_blocks (v t d : Fin 2→ℕ) (A F : Fin 2→ℚ)
    (pos : ∀i,1≤v i) (sumv : ∑i,v i=8) (degrees : (∑i,t i)+12=∑i,d i)
    (one : ∀i,1≤A i) (lower : ∀i,32/33≤F i)
    (value : ∀i,A i*F i*2^(d i)=(3:ℚ)^(v i)*2^(t i)) :
    ∀i, (v i=1 ∧ A i*F i=3/2) ∨ (v i=7 ∧ A i*F i=2187/2048) ∨
      (v i=2 ∧ A i*F i=9/8) ∨ (v i=6 ∧ A i*F i=729/512) ∨
      (v i=4 ∧ A i*F i=81/64) := by
  let k (x : ℕ) := if x=7 then 11 else 3*x/2
  have vs : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have ds : (t 0+t 1)+12=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have p0 := pos 0
  have p1 := pos 1
  have vs7 (i : Fin 2) : v i≤7 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  have cap (i : Fin 2) : d i≤t i+k (v i) := by
    by_contra! huge
    have table : ∀x : Fin 8,1≤x.val →
        (3:ℚ)^x.val < (32/33)*(2:ℚ)^(k x.val+1) := by decide +kernel
    have small := table ⟨v i,by have := vs7 i; omega⟩ (pos i)
    have exp : (2:ℚ)^(t i+(k (v i)+1))≤2^(d i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at exp
    have f := (lower i).trans (le_mul_of_one_le_left (by linarith [lower i] : 0≤F i) (one i))
    have comp := mul_le_mul_of_nonneg_right f (by positivity : (0:ℚ)≤2^(d i))
    rw [value i] at comp
    have a := mul_le_mul_of_nonneg_left exp (by norm_num : (0:ℚ)≤32/33)
    have b := mul_lt_mul_of_pos_right small (by positivity : (0:ℚ)<2^(t i))
    nlinarith only [a,b,comp]
  have c0 := cap 0
  have c1 := cap 1
  have ktbl : ∀x y : Fin 8,1≤x.val → 1≤y.val → x.val+y.val=8 →
      k x.val+k y.val≤12 ∧ (12≤k x.val+k y.val →
        (x.val=1 ∨ x.val=2 ∨ x.val=4 ∨ x.val=6 ∨ x.val=7) ∧
        (y.val=1 ∨ y.val=2 ∨ y.val=4 ∨ y.val=6 ∨ y.val=7)) := by decide +kernel
  have tp := ktbl ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ p0 p1 vs
  change k (v 0)+k (v 1)≤12 ∧ _ at tp
  have enough : 12≤k (v 0)+k (v 1) := by omega
  have ks := tp.2 (show 12≤k (v 0)+k (v 1) from enough)
  change (v 0=1 ∨ v 0=2 ∨ v 0=4 ∨ v 0=6 ∨ v 0=7) ∧
      (v 1=1 ∨ v 1=2 ∨ v 1=4 ∨ v 1=6 ∨ v 1=7) at ks
  have eqs (i : Fin 2) : d i=t i+k (v i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  intro i
  have e := value i
  rw [eqs,pow_add] at e
  have cancel : A i*F i*(2:ℚ)^(k (v i))=(3:ℚ)^(v i) := by
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [e]
  have options : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    fin_cases i
    · exact ks.1
    · exact ks.2
  rcases options with h|h|h|h|h
  · exact Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)

end E11TwoScalar

namespace EvenMersenneTail

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Even b) (away : q≠2^(b+1)-1) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (8*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have avoid : e≠b+1 := by
    intro same
    have qq : q=2^(b+1)-1 := by rw [same] at he; omega
    exact away qq
  have bb := Nat.even_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-3)/2
  have hade : e=b+3+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

theorem leaf_bound {b : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (L : Finset ℕ) (avoid : 2^(b+1)-1∉L)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (8*(2:ℚ)^b)/(8*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(8*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb (fun eq=>avoid (eq ▸ hq)) hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (8*(2:ℚ)^b*4^j)/(8*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=8*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=8*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 8*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 8*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

theorem no_zero_component {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (avoid : 2^(b+1)-1∉L) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L avoid (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hcmp : 8*B/(8*B-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith only [hB]
  have hA : A ≤ 4*B/(4*B-3) := (graham.trans ht).trans hcmp
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

theorem no_zero_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (avoid : 2^(b+1)-1∉Q) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L (fun h=>avoid (Finset.mem_filter.mp h).1) _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end EvenMersenneTail

namespace E11TwoForest

open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)

open BinarySourceComponent (component_set component_primes component_factorization)

private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : ∏ i,C i =S) (hq : q.Prime) (_hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣∏i,C i := hS
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact (mul_dvd_mul hj hi).trans hd

private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : ∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀i,∀q∈Q,q∣2^a+1 → (q∈T i ↔ q∣C i)) ∧
      (∀i,∀q∈T i,q∣C i ∨ ∃p∈T i,q∣p+1) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact dvd_prod_of_mem C (mem_univ i)
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*6561*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^13 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 (hQ q hq).2.2 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),rootT,inc,?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*8192*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨8192,by change (2^a+1)*8192*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*8192; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end E11TwoForest

namespace E11TwoForest

open Finset

theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 2)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 2) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 1*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+12=a ∧ (∑i,(X i).factorization 3)=8 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (1:ℕ).factorization p+(∑i,(X i).factorization p)+(8192:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(6561:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (1*(∏i,X i)*8192).factorization p=(2^(a+1)*6561*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (1:ℕ).factorization 2=0 by decide +kernel, show (8192:ℕ).factorization 2=13 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (6561:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (1:ℕ).factorization 3=0 by decide +kernel, show (8192:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (6561:ℕ).factorization 3=8 by decide +kernel] at hthree
  omega

theorem abundance_lt_two {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q)) :
    (∏ q∈Q,(1+1/(q:ℚ)))<2 := by
  have hp : 0<∏ q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  suffices hn : (∏ q∈Q,(q+1)) < 2*(∏ q∈Q,q) by exact_mod_cast hn
  by_contra! h
  have small : 2^(a+1)*6561 < (2^a+1)*8192*2 := by rw [pow_succ]; omega
  have hlt := Nat.mul_lt_mul_of_pos_right small hp
  have hle := Nat.mul_le_mul_left ((2^a+1)*8192) h
  rw [E] at hle
  nlinarith only [hlt,hle]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)

end E11TwoForest

end EvenE11Adapt

namespace EvenE11Adapt.E11TwoForest

open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow)

theorem even_data {a r b u : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : (∏i,C i)=2^a+1)
    (degree : (∑i,d i)=a) (approx : ∀i,(C i:ℚ)=F i*(2:ℚ)^(d i))
    (wide : ∀i,32/33≤F i) (one_tail : F 1≤1)
    (time : Even b) (large : 3≤b) (ru : 2≤u) (trigger : ∀U : Finset ℕ, U⊆Q →
      (∀q∈Q,q∣2^a+1 → (q∈U ↔ q∣C 1)) →
      (∀q∈U,q∣C 1 ∨ ∃p∈U,q∣p+1) →
      (2^(b+1)-1∉U ∨ (∃p∈U,3∣p+1) ∨
        (∏q∈U,(1+1/(q:ℚ)))≠(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)))
    (tail : 1/F 1=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (rQ : r∈Q) (root : r∣C 0) (paid : 3∣r+1) :
    ∃(T : Fin 2→Finset ℕ)(v : Fin 2→ℕ),
      (∀i,T i⊆Q) ∧ (∀q∈Q,∃!i,q∈T i) ∧ r∈T 0 ∧
      (∀p∈Q,¬r∣p+1) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀q∈Q,∀p∈Q,∀w∈Q,q∣p+1 → q∣w+1 → p=w) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∑i,v i)=8 ∧ (∀i,(∑q∈T i,(q+1).factorization 3)≤v i) ∧
      (∀i,1≤E5RemainderLeaves.abundance (T i) ∧ E5RemainderLeaves.abundance (T i)<2) ∧
      (∀i,let X:=E5RemainderLeaves.abundance (T i)*F i
        (v i=1 ∧ X=3/2) ∨ (v i=7 ∧ X=2187/2048) ∨ (v i=2 ∧ X=9/8) ∨
        (v i=6 ∧ X=729/512) ∨ (v i=4 ∧ X=81/64)) := by
  classical
  obtain ⟨T,sub,part,rootT,inc,fac,closed,unique⟩:=grouped hQ E C source
  let X (i : Fin 2) := C i*∏q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let v (i : Fin 2) := (X i).factorization 3
  let A (i : Fin 2) : ℚ := ∏q∈T i,(1+1/(q:ℚ))
  have cdiv (i : Fin 2) : C i∣2^a+1 := source ▸ dvd_prod_of_mem C (mem_univ i)
  have cpos (i : Fin 2) : 0<C i := Nat.pos_of_dvd_of_pos (cdiv i) (by positivity)
  have xpos (i : Fin 2) : 0<X i := Nat.mul_pos (cpos i) (prod_pos fun p _=>by omega)
  have inzero := (rootT 0 r rQ (root.trans (cdiv 0))).mpr root
  have ef : 1*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    rw [one_mul,hc,source,←E]
    ring
  obtain ⟨sum2,sumv⟩:=budgets hQ X xpos ef
  have sumd : (∑i,t i)+12=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _=>one q)
  have hAl (i : Fin 2) : A i<2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ=>1+1/(q:ℚ)) (sub i)
      (fun q _=>by positivity) (fun q _ _=>one q)).trans_lt
      (abundance_lt_two (fun q hq=>(hQ q hq).1) E)
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(v i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq=>(hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1):ℕ):ℚ)=
        (2:ℚ)^(t i)*3^(v i)*((∏q∈T i,q:ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq=>(hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    rw [mul_assoc,←approx i,raw i]
  have positive (i : Fin 2) : 1≤v i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact Nat.prime_three.factorization_pos_of_dvd (xpos 0).ne'
        ((paid.trans (dvd_prod_of_mem (fun q:ℕ=>q+1) inzero)).mul_left (C 0))
    · by_contra! zero
      rcases trigger (T 1) (sub 1) (rootT 1) (inc 1) with avoid|⟨p,hp,pay⟩|off
      · have hclosed : ∀p∈T 1,∀q,q.Prime → q≠2 → q∣p+1 → q∈T 1 := by
          intro p hp q qp q2 qd
          by_cases q3 : q=3
          · subst q
            have hd : 3∣X 1 := (qd.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hp)).mul_left (C 1)
            have cost : 1≤v 1 := Nat.prime_three.factorization_pos_of_dvd (xpos 1).ne' hd
            omega
          · exact closed 1 p hp q qp q2 q3 qd
        have obs : A 1≠1/F 1 := by
          rw [tail]
          exact EvenMersenneTail.no_zero_forest time large ru (T 1) avoid
            (fun q h=>⟨(hQ q (sub 1 h)).1,(hQ q (sub 1 h)).2.1⟩) hclosed
            (fun q h p hp z hz=>unique q (sub 1 h) p (sub 1 hp) z (sub 1 hz))
        exact (not_le_of_gt zero) (FourGeometricBlocks.positive_charge (hA 1) (hAl 1)
          (by linarith [wide 1]) one_tail (value 1) obs)
      · have hd : 3∣X 1 := (pay.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hp)).mul_left (C 1)
        exact (not_le_of_gt zero) (Nat.prime_three.factorization_pos_of_dvd (xpos 1).ne' hd)
      · have obs : A 1≠1/F 1 := by rw [tail]; exact off
        exact (not_le_of_gt zero) (FourGeometricBlocks.positive_charge (hA 1) (hAl 1)
          (by linarith [wide 1]) one_tail (value 1) obs)
  have bk : ∀z,z.Prime → z∣6561 → z∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=8) Nat.prime_three
  have oo (z : ℕ) (h : z∈Q) := And.intro (hQ z h).1 (hQ z h).2.1
  obtain ⟨_,_,_,sep,_,nosq,_,_⟩:=facts oo bk E
  have nofeed := sep r (hQ r rQ).1 (hQ r rQ).2.1 (by simpa using (hQ r rQ).2.2) (root.trans (cdiv 0))
  have actual (i : Fin 2) : A i=E5RemainderLeaves.abundance (T i) := by
    apply prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (hQ q (sub i hq)).1.ne_zero
    field_simp
  have scalar:=E11TwoScalar.two_blocks v t d A F positive sumv sumd hA wide value
  refine ⟨T,v,sub,part,inzero,nofeed,closed,unique,?_,sumv,?_,?_,?_⟩
  · intro i p hp q pr q2 q3 _ qsq
    exact nosq q pr q2 (by simpa using q3) p (sub i hp) (by simpa only [pow_two] using qsq)
  · intro i
    have pp : (∏q∈T i,(q+1))≠0 := (prod_pos (fun q _=>by omega)).ne'
    change (∑q∈T i,(q+1).factorization 3)≤(C i*∏q∈T i,(q+1)).factorization 3
    rw [Nat.factorization_mul (cpos i).ne' pp,Finsupp.add_apply,Nat.factorization_prod_apply (fun q _=>by omega)]
    omega
  · intro i; rw [←actual]; exact ⟨hA i,hAl i⟩
  · intro i; rw [←actual]; exact scalar i

end EvenE11Adapt.E11TwoForest

namespace EvenE11Adapt.EvenGap

open Finset E5RemainderLeaves

private def rate (k : ℕ) : ℚ := if k=1 then 3/2 else if k=2 then 9/8 else if k=4 then 81/64
  else if k=6 then 729/512 else 2187/2048

private structure WideLayout (Q : Finset ℕ) (T : Fin 2 → Finset ℕ) (v : Fin 2 → ℕ) : Prop where
  valid : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3
  five : 5∈Q
  eleven : 11∈Q
  fixed : Disjoint Q {3,7,17,67,83,331,661}
  sub : ∀i,T i⊆Q
  part : ∀q∈Q,∃!i,q∈T i
  closed : ∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i
  unique : ∀q∈Q,∀p∈Q,∀w∈Q,q∣p+1 → q∣w+1 → p=w
  square : ∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  money : (∑i,v i)=8
  spend : ∀i,(∑p∈T i,(p+1).factorization 3)+(if i=0 then 1 else 0)≤v i
  choice : ∀i,v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7
  bound : ∀i,(rate (v i)-1/(2:ℚ)^25≤abundance (T i) ∧ abundance (T i)≤rate (v i)+1/(2:ℚ)^50) ∧
    (i=0 → abundance (T i)≤rate (v i)) ∧ (i=1 → rate (v i)-1/(2:ℚ)^50≤abundance (T i))

theorem wide_prune {a r b u : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (five : 5∈Q) (eleven : 11∈Q) (fixed : Disjoint Q {3,7,17,67,83,331,661})
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : (∏i,C i)=2^a+1)
    (degree : (∑i,d i)=a) (approx : ∀i,(C i:ℚ)=F i*(2:ℚ)^(d i))
    (wide : ∀i,32/33≤F i) (one_tail : F 1≤1)
    (time : Even b) (large : 3≤b) (ru : 2≤u) (trigger : ∀U : Finset ℕ, U⊆Q →
      (∀q∈Q,q∣2^a+1 → (q∈U ↔ q∣C 1)) →
      (∀q∈U,q∣C 1 ∨ ∃p∈U,q∣p+1) →
      (2^(b+1)-1∉U ∨ (∃p∈U,3∣p+1) ∨
        (∏q∈U,(1+1/(q:ℚ)))≠(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)))
    (tail : 1/F 1=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (rQ : r∈Q) (root : r∣C 0) (paid : 3∣r+1) (big : 2^27≤r) (headOne : 1≤F 0)
    (fplus : ∀i,F i≤1+1/(2:ℚ)^55) (fminus : ∀i,1≤(1+1/(2:ℚ)^55)*F i) :
    ∃(Q' : Finset ℕ)(T' : Fin 2→Finset ℕ)(v : Fin 2→ℕ),WideLayout Q' T' v := by
  classical
  obtain ⟨T,v,sub,part,inzero,nofeed,closed,unique,square,money,spend,arange,rates⟩:=
    E11TwoForest.even_data hQ E C d F source degree approx wide one_tail time large ru trigger tail rQ root paid
  let Q' := Q.erase r
  let T' (i : Fin 2) := (T i).erase r
  have valid (p : ℕ) (h : p∈Q') := hQ p (mem_of_mem_erase h)
  have sub' (i : Fin 2) : T' i⊆Q' := fun z h=>mem_erase.mpr ⟨(mem_erase.mp h).1,sub i (mem_erase.mp h).2⟩
  have part' (q : ℕ) (hq : q∈Q') : ∃!i,q∈T' i := by
    obtain ⟨i,hi,hu⟩:=part q (mem_of_mem_erase hq)
    exact ⟨i,mem_erase.mpr ⟨(mem_erase.mp hq).1,hi⟩,fun j hj=>hu j (mem_of_mem_erase hj)⟩
  have closed' (i : Fin 2) (p : ℕ) (hp : p∈T' i) (q : ℕ) (pr : q.Prime)
      (q2 : q≠2) (q3 : q≠3) (qd : q∣p+1) : q∈T' i := by
    have pQ:=sub i (mem_of_mem_erase hp)
    exact mem_erase.mpr ⟨fun eq=>nofeed p pQ (eq ▸ qd),closed i p (mem_of_mem_erase hp) q pr q2 q3 qd⟩
  have spend' (i : Fin 2) : (∑p∈T' i,(p+1).factorization 3)+(if i=0 then 1 else 0)≤v i := by
    by_cases eq : i=0
    · subst i
      have parts:=sum_erase_add (T 0) (fun p:ℕ=>(p+1).factorization 3) inzero
      have pos:=Nat.prime_three.factorization_pos_of_dvd (n:=r+1) (by omega) paid
      have budget:=spend 0
      change (∑p∈(T 0).erase r,(p+1).factorization 3)+1≤v 0
      omega
    · rw [if_neg eq,add_zero]
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset r (T i)) (fun q _ _=>Nat.zero_le _)).trans (spend i)
  have choice (i : Fin 2) : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    rcases rates i with h|h|h|h|h <;> omega
  have value (i : Fin 2) : abundance (T i)*F i=rate (v i) := by
    rcases rates i with h|h|h|h|h <;> obtain ⟨vEq,eq⟩:=h <;> simpa [rate,vEq] using eq
  have largeR : (2:ℚ)^27≤r := by exact_mod_cast big
  have factorR : (((r:ℚ)+1)/r)≤1+1/(2:ℚ)^27 := by
    have rz : (r:ℚ)≠0 := (lt_of_lt_of_le (by norm_num : (0:ℚ)<2^27) largeR).ne'
    calc ((r:ℚ)+1)/r = 1+1/(r:ℚ) := by field_simp
         _ ≤ _ := by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^27) largeR]
  have win (i : Fin 2) : (rate (v i)-1/(2:ℚ)^25≤abundance (T' i) ∧
      abundance (T' i)≤rate (v i)+1/(2:ℚ)^50) ∧
      (i=0 → abundance (T' i)≤rate (v i)) ∧ (i=1 → rate (v i)-1/(2:ℚ)^50≤abundance (T' i)) := by
    let A:=abundance (T i)
    let Y:=abundance (T' i)
    let R:=rate (v i)
    have aa : 0≤A := zero_le_one.trans (arange i).1
    have upperA : A≤2 := (arange i).2.le
    have yn : 0≤Y := prod_nonneg (fun p _=>by positivity)
    have ya : Y≤A :=
      prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ=>((q:ℚ)+1)/q) (erase_subset r (T i))
        (fun q _=>by positivity) (fun q h _=>by
          have qpos : (0:ℚ)<q := by exact_mod_cast (hQ q (sub i h)).1.pos
          apply (le_div_iff₀ qpos).mpr
          linarith)
    have ay : A≤(1+1/(2:ℚ)^27)*Y := by
      by_cases hr : r∈T i
      · have prod := prod_erase_mul (T i) (fun q:ℕ=>((q:ℚ)+1)/q) hr
        change Y*(((r:ℚ)+1)/r)=A at prod
        rw [←prod,mul_comm Y]
        exact mul_le_mul_of_nonneg_right factorR yn
      · have same : Y=A := by simp [Y,A,T',erase_eq_of_notMem hr]
        rw [same]
        exact le_mul_of_one_le_left aa (by norm_num)
    have rbound : R≤2 := by
      rcases choice i with eq|eq|eq|eq|eq <;> norm_num [R,rate,eq]
    have star : R≤A*(1+1/(2:ℚ)^55) := by
      dsimp only [R]
      rw [←value i]
      exact mul_le_mul_of_nonneg_left (fplus i) aa
    have back : A≤(1+1/(2:ℚ)^55)*R := calc
      A=A*1 := (mul_one _).symm
      _≤A*((1+1/(2:ℚ)^55)*F i) := mul_le_mul_of_nonneg_left (fminus i) aa
      _=(1+1/(2:ℚ)^55)*R := by dsimp only [R]; rw [←value i]; change _=_*(A*F i); ring
    have first (hi : i=0) : Y≤R := by
      have posF : 1≤F i := hi ▸ headOne
      exact ya.trans ((le_mul_of_one_le_right aa posF).trans_eq (value i))
    have keep (hi : i=1) : Y=A := by
      have gone : r∉T i := by
        intro hr
        have eq : (0:Fin 2)=i := (part r rQ).unique inzero hr
        omega
      simp [Y,A,T',erase_eq_of_notMem gone]
    change (R-1/(2:ℚ)^25≤Y ∧ Y≤R+1/(2:ℚ)^50) ∧
      (i=0 → Y≤R) ∧ (i=1 → R-1/(2:ℚ)^50≤Y)
    refine ⟨?_,first,?_⟩
    · norm_num at star back ay ⊢
      constructor <;> linarith
    · intro hi
      rw [keep hi]
      norm_num at star ⊢
      linarith
  refine ⟨Q',T',v,⟨valid,mem_erase.mpr ⟨by omega,five⟩,mem_erase.mpr ⟨by omega,eleven⟩,
    fixed.mono_left (erase_subset _ _),sub',part',closed',?_,?_,money,spend',choice,win⟩⟩
  · intro q h p hp z hz
    exact unique q (mem_of_mem_erase h) p (mem_of_mem_erase hp) z (mem_of_mem_erase hz)
  · intro i p hp
    exact square i p (mem_of_mem_erase hp)

end EvenE11Adapt.EvenGap

namespace E11CompositeOffset

open Finset

theorem stripped_three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

end E11CompositeOffset

namespace E11HighOrders

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem not_leaf {r : ℕ} (high : 256∣r-1) (large : 2500≤r)
    (v3 : (r+1).factorization 3≤8)
    (leaf : ∀p : ℕ,p.Prime → p≠2 → p∣r+1 → p=3) : False := by
  classical
  have nz : r+1≠0 := by omega
  have sup : (r+1).primeFactors⊆({2,3}:Finset ℕ) := by
    intro p hp
    by_cases p2 : p=2
    · simp [p2]
    · have p3:=leaf p (Nat.prime_of_mem_primeFactors hp) p2 (Nat.dvd_of_mem_primeFactors hp)
      simp [p3]
  have expand := prod_subset (f:=fun p:ℕ=>p^(r+1).factorization p) sup (by
    intro p h notIn
    have hp : p.Prime := by
      rcases mem_insert.mp h with eq|eq
      · exact eq ▸ Nat.prime_two
      · exact (mem_singleton.mp eq) ▸ Nat.prime_three
    have no : ¬p∣r+1 := fun d=>notIn (Nat.mem_primeFactors.mpr ⟨hp,d,nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd no,pow_zero])
  rw [prod_primeFactors_pow_self nz] at expand
  have form : r+1=2^(r+1).factorization 2*3^(r+1).factorization 3 := by
    simpa only [prod_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),prod_singleton] using expand
  have j : (r+1).factorization 2=1 := by
    have lo:=Nat.prime_two.factorization_pos_of_dvd nz (by omega)
    have hi : ¬2≤(r+1).factorization 2 := by
      intro k
      have d : 4∣r+1 := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr k
      omega
    omega
  rw [j,pow_one] at form
  generalize h : (r+1).factorization 3=t at form v3
  interval_cases t <;> norm_num at form <;> omega

end E11HighOrders

namespace E1052ElevenForced

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem eleven_from_nonterminal {a r : ℕ} {Q : Finset ℕ} (ha : 10≤a) (rQ : r∈Q) (high : 256∣r-1) (large : 2500≤r) (paid : 3∣r+1)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠7 ∧ q≠17)
    (E : (2^a+1)*8192*∏ p∈Q,(p+1) = 2^(a+1)*6561*∏ p∈Q,p) :
    11∈Q := by
  classical
  by_contra h11
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c∣6561 → c∈({3}:Finset ℕ) at bk
  have hb (p : ℕ) (hp : p∈Q) : 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p :=
    weight_bounds (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    bk (by decide) E weight hb (fun p hp c hc hd _ hne =>
      weight_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
        (hQ c hc).2.2.1 (hQ c hc).2.2.2.1 hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q∈M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hpr hc2 hd
    exact hnd ((mem_singleton.mp (leaf q hql c hpr hc2 hd)) ▸ hd)
  have mB := mersenne_bound weight M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have hp : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1,(hb q hq).2⟩)
    (by norm_num [weight])
  have sub : T⊆Q := (filter_subset _ _).trans hL
  have t8:=E11CompositeOffset.stripped_three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have charge:=(single_le_sum (f:=fun p:ℕ=>(p+1).factorization 3) (fun _ _=>Nat.zero_le _) rQ).trans t8
  have gone : r∉T := by
    intro rT
    have rL: r∈L := (mem_filter.mp rT).1
    exact E11HighOrders.not_leaf high large charge (fun p pr p2 d=>mem_singleton.mp (leaf r rL p pr p2 d))
  have sm : ∑ q∈T,(q+1).factorization 3 ≤ 7 := by
    have inc : insert r T⊆Q := insert_subset_iff.mpr ⟨rQ,sub⟩
    have tot:= (sum_le_sum_of_subset_of_nonneg (f:=fun q:ℕ=>(q+1).factorization 3) inc
        (fun _ _ _=>Nat.zero_le _)).trans t8
    rw [sum_insert gone] at tot
    have cost:=Nat.prime_three.factorization_pos_of_dvd (n:=r+1) (by omega) paid
    omega
  have tB := mixed_bound T (fun q h => by
    obtain ⟨pr,h2,h3,h7,h17⟩ := hQ q (sub h)
    exact ⟨pr,h2,h7,fun he => h11 (he ▸ sub h),h17,(mem_filter.mp h).2,
      fun c hc => or_iff_not_imp_left.mpr (fun hc2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 c (Nat.prime_of_mem_primeFactors hc)
          hc2 (Nat.dvd_of_mem_primeFactors hc)))⟩) sm
  have eq : (∏ q∈T,weight q)*(∏ q∈M,weight q)=∏ q∈L,weight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←eq] at main
  have mp : 0 ≤ ∏ q∈M,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1
  have tp : 0 ≤ ∏ q∈T,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (sub h)).1
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q∈T,weight q)*(∏ q∈M,weight q)) ≤
      (1025/1024)*(8192/6561)*(((128/97)*(18/17)*(36/35)*regularRate^4)*
      ((weight 3*weight 7*weight 31*weight 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [weight,regularRate]
  exact (not_lt_of_ge main) upper

end E1052ElevenForced

namespace E11HighOrders

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem eleven_from_large_seed {a r : ℕ} {Q : Finset ℕ} (a12 : 12≤a)
    (val : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (fixed : Disjoint Q {3,7,17,67,83,331,661})
    (rQ : r∈Q) (order : 256∣r-1) (large : 2500≤r) (paid : 3∣r+1) : 11∈Q := by
  apply E1052ElevenForced.eleven_from_nonterminal (by omega) rQ order large paid _ E
  intro q h
  have ne (p : ℕ) (x : p∈({3,7,17,67,83,331,661}:Finset ℕ)) : q≠p :=
    fun he=>disjoint_left.mp fixed h (he ▸ x)
  exact ⟨(val q h).1,(val q h).2.1,(val q h).2.2,ne 7 (by decide),ne 17 (by decide)⟩

end E11HighOrders

namespace E11FermatBase

private def squareResidue (m : ℕ) : ℕ→ℕ
  | 0 => 2%m
  | k+1 => (squareResidue m k)^2%m

private theorem squareResidue_spec (m k : ℕ) : squareResidue m k=2^(2^k)%m := by
  induction k with
  | zero => simp [squareResidue]
  | succ k ih =>
    rw [squareResidue,ih,pow_succ (2:ℕ) k,pow_mul]
    exact (Nat.pow_mod _ 2 m).symm

private theorem table : ∀j : Fin 64,
    (2^21*j.val+1)%3=2 → squareResidue (2^21*j.val+1) 27≠1 := by decide +kernel

private theorem cycle_computation {s k p : ℕ} (pp : 1<p) (sk : s+1≤k)
    (cycle : (2:ZMod p)^(2^(s+1))=1) : squareResidue p k=1 := by
  obtain ⟨h,hh⟩:=pow_dvd_pow (2:ℕ) sk
  have top : (2:ZMod p)^(2^k)=1 := by rw [hh,pow_mul,cycle,one_pow]
  rw [squareResidue_spec]
  have z := (ZMod.natCast_eq_natCast_iff (2^(2^k)) 1 p).mp (by push_cast; exact top)
  change 2^(2^k)%p=1%p at z
  rwa [Nat.mod_eq_of_lt pp] at z

theorem source_lower {s p : ℕ} (large : 20 ≤ s) (pr : p.Prime) (neg : p%3=2)
    (root : p∣2^(2^s)+1) : 2^27≤p := by
  have pos : 0<(2:ℕ)^s := by positivity
  have away : p≠2 := by
    rintro rfl
    have dv:=dvd_pow_self 2 pos.ne'
    omega
  have dy:=E11CompositeOffset.full_dyadic_order (s:=s) pr away (dvd_refl (2^s)) root
  have pp:=pr.two_le
  have deg:=Nat.le_of_dvd (show 0<p-1 by omega) dy
  by_contra! small
  have s27 : s+1≤27 := by
    by_contra! huge
    have g:=Nat.pow_le_pow_right (n:=2) (by decide) (show 28 ≤ s+1 by omega)
    norm_num at g small
    omega
  have negZ : (2:ZMod p)^(2^s)= -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr root
    push_cast at z
    linear_combination z
  have cyc : (2:ZMod p)^(2^(s+1))=1 := by
    rw [pow_succ (2:ℕ) s,pow_mul,negZ]
    norm_num
  have eq := cycle_computation (by omega : 1<p) s27 cyc
  have d : 2^21∣p-1 := (pow_dvd_pow (2:ℕ) (show 21 ≤ s+1 by omega)).trans dy
  obtain ⟨j,hj⟩:=d
  have j64 : j<64 := by norm_num at hj small; omega
  have form : 2^21*j+1=p := by omega
  have fail:=table ⟨j,j64⟩
  change (2^21*j+1)%3=2 → squareResidue (2^21*j+1) 27≠1 at fail
  rw [form] at fail
  exact fail neg eq

end E11FermatBase

namespace E11HighOrders

open Finset Erdos1052 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem residue_source {a : ℕ} (ea : 2∣a) : (2^a+1)%3=2 := by
  obtain ⟨k,h⟩:=ea
  rw [h,pow_mul,Nat.add_mod,Nat.pow_mod]
  norm_num

private abbrev strippedBan : Finset ℕ := {3,7,17,67,83,331,661}

theorem stripped_data {n : ℕ} (perfect : IsUnitaryPerfect n)
    (repeats : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (eleven : n.factorization 3=11) (five : 5∣n) :
    ∃Q : Finset ℕ,(∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      ((2^(padicValNat 2 n)+1)*8192*∏p∈Q,(p+1)=2^(padicValNat 2 n+1)*6561*∏p∈Q,p) ∧
      5∈Q ∧ Disjoint Q strippedBan ∧ ∀p∈Q,p∣n := by
  classical
  have hn0:=perfect.2.ne'
  have hs : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have rp:=Nat.prime_of_mem_primeFactors hr
    have pos:=rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have tiny : ¬2≤n.factorization r := fun h=>hr3 ((repeats r).mp ⟨rp,hr2,(rp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3pf : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩:=kernel_balance_one perfect h3pf (by decide) hs
  rw [eleven,Nat.factorization_def n Nat.prime_two] at E
  let P:=(n.primeFactors.erase 2).filter (fun r=>¬r∈({3}:Finset ℕ))
  let B : Finset ℕ := {7,17,67,83,331,661}
  let Q:=P\B
  have no3 : 3∉P := by simp [P]
  obtain ⟨advance,_,_,_,_,_,from3,_⟩:=facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have fixed:=E1052Strip.forced_fixed advance from3
  refine ⟨Q,?_,E1052Strip.strip_eleven fixed E,?_,?_,?_⟩
  · intro z h
    have hz : z∈P := (mem_sdiff.mp h).1
    exact ⟨(hP z hz).1,(hP z hz).2,fun e=>no3 (e ▸ hz)⟩
  · have h5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),five,hn0⟩
    simpa [Q,P,B] using h5
  · rw [disjoint_left]
    intro z h hz
    have hPz:=mem_sdiff.mp h
    change z∈insert 3 B at hz
    rcases mem_insert.mp hz with rfl|hB
    · exact no3 hPz.1
    · exact hPz.2 hB
  · intro z h
    exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp h).1).1)

end E11HighOrders

namespace E11HighGeom

private theorem negative_prime {N : ℕ} (res : N%3=2) : ∃p : ℕ,p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! none
  have all (p : ℕ) (h : p∈N.primeFactorsList) : p%3=1 := by
    have pp:=Nat.prime_of_mem_primeFactorsList h
    have pd:=Nat.dvd_of_mem_primeFactorsList h
    have no:=none p pp pd
    have nz : p%3≠0 := fun z => (show ¬3∣N by omega) ((Nat.dvd_of_mod_eq_zero z).trans pd)
    omega
  have prodOne (L : List ℕ) (good : ∀x∈L,x%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons x L ih => rw [List.prod_cons,Nat.mul_mod,good x (by simp),ih (fun t h => good t (by simp [h]))]
  have eq:=prodOne _ all
  rw [Nat.prod_primeFactorsList (by omega : N≠0)] at eq
  omega

end E11HighGeom

namespace E11HighGeom

open Finset Erdos1052 EvenE11Adapt.E11ThreeTowerData

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem base_witness {b : ℕ} (large : 55≤b) (multi : 2^20∣b) :
    ∃p : ℕ,p.Prime ∧ p∣2^b+1 ∧ p%3=2 ∧ 2^27≤p ∧ 256∣p-1 := by
  let s:=b.factorization 2
  let w:=b/(2^s)
  have nz : b≠0 := by omega
  have largeS : 20 ≤ s := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp multi
  have clean : ¬2∣w := Nat.not_dvd_ordCompl Nat.prime_two nz
  have ow : Odd w := Nat.odd_iff.mpr (by omega)
  have eq : b=2^s*w := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
  have eb : 2∣2^s := dvd_pow_self 2 (by omega : s≠0)
  have res:=E11HighOrders.residue_source eb
  obtain ⟨p,pp,small,neg⟩:=negative_prime res
  have into : 2^(2^s)+1∣2^b+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^(2^s)) 1 ow
  have pl:=E11FermatBase.source_lower largeS pp neg small
  have dy:=E11CompositeOffset.full_dyadic_order (s:=s) pp (by omega) (dvd_refl (2^s)) small
  have dv : 256∣2^(s+1) := pow_dvd_pow (2:ℕ) (show 8 ≤ s+1 by omega)
  exact ⟨p,pp,small.trans into,neg,pl,dv.trans dy⟩

theorem split_trigger {a b u : ℕ} {Q : Finset ℕ}
    (deny : ∀(Q' : Finset ℕ)(T : Fin 2→Finset ℕ)(v : Fin 2→ℕ),
      EvenE11Adapt.EvenGap.WideLayout Q' T v → False)
    (val : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (five : 5∈Q) (ban : Disjoint Q {3,7,17,67,83,331,661})
    (large : 55≤b) (multi : 2^20∣b) (ou : Odd u) (two : 2≤u) (shape : a=b*u)
    (trigger : ∀(c:ℕ), 2^(b*u)+1=(2^b+1)*c → ∀U : Finset ℕ, U⊆Q →
      (∀q∈Q,q∣2^a+1 → (q∈U ↔ q∣c)) →
      (∀q∈U,q∣c ∨ ∃p∈U,q∣p+1) →
      (2^(b+1)-1∉U ∨ (∃p∈U,3∣p+1) ∨
        (∏q∈U,(1+1/(q:ℚ)))≠(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))) : False := by
  classical
  obtain ⟨r,pr,rb,neg,rBig,order⟩:=base_witness large multi
  obtain ⟨c,cc⟩:=extract_step b ou
  have cb : 2^b+1∣2^a+1 := shape ▸ (show 2^b+1∣2^(b*u)+1 from ⟨c,cc⟩)
  have oo (p : ℕ) (h : p∈Q) := And.intro (val p h).1 (val p h).2.1
  have bk : ∀p,p.Prime → p∣6561 → p∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=8) Nat.prime_three
  obtain ⟨_,seed,_,_,_,_,_,_⟩:=facts oo bk E
  have rQ:=seed r pr (by omega) (by simp; omega) (rb.trans cb)
  have payment : 3∣r+1 := by omega
  have db:=le_mul b two
  have eleven:=E11HighOrders.eleven_from_large_seed (by omega) val E ban rQ order (by omega) payment
  let C : Fin 2→ℕ := ![2^b+1,c]
  let d : Fin 2→ℕ := ![b,b*u-b]
  let F : Fin 2→ℚ := ![bump b,corr b u]
  have product : (∏i,C i)=2^a+1 := by simpa [C,Fin.prod_univ_two,shape] using cc.symm
  have degree : (∑i,d i)=a := by simp [d,Fin.sum_univ_two]; omega
  have approx (i : Fin 2) : (C i:ℚ)=F i*(2:ℚ)^(d i) := by
    fin_cases i
    · change ((2^b+1:ℕ):ℚ)=bump b*(2:ℚ)^b
      rw [bump_spec]
      push_cast
      rfl
    · exact step_scalar two cc
  have width (i : Fin 2) : 32/33≤F i := by
    fin_cases i
    · exact (by norm_num : (32/33:ℚ)≤1).trans (bump_one b)
    · exact (corr_bounds (by omega : 5≤b) two).1
  have eb : Even b := even_iff_two_dvd.mpr ((by decide : 2∣2^20).trans multi)
  have upper (i : Fin 2) : F i≤1+1/(2:ℚ)^55 := by
    change F i≤bump 55
    fin_cases i
    · exact bump_anti large
    · exact (corr_bounds (by omega : 5≤b) two).2.trans (bump_one 55)
  have lower (i : Fin 2) : 1≤(1+1/(2:ℚ)^55)*F i := by
    change 1≤bump 55*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 55) (bump_one b)
    · have pos : 0≤corr b u := div_nonneg (bump_pos _).le (bump_pos _).le
      calc 1 ≤ bump (b*u) := bump_one _
           _ = bump b*corr b u := by unfold corr; field_simp [(bump_pos b).ne']
           _ ≤ _ := mul_le_mul_of_nonneg_right (bump_anti large) pos
  obtain ⟨Q',T,v,ready⟩:=EvenE11Adapt.EvenGap.wide_prune val E five eleven ban C d F product degree
    approx width (corr_bounds (by omega : 5≤b) two).2 eb (by omega) two (trigger c cc) (reciprocal b u)
    rQ rb payment rBig (bump_one b) upper lower
  exact deny Q' T v ready

end E11HighGeom

namespace EvenE11Adapt

namespace E5RemainderLeaves

open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)

theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)

private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30) (gsize : 2≤g ∧ g≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ ¬p.Prime) :
    abundance Q≤abundance K*(((∏q∈roots K,cap (f q))*cap g^t)*
      ((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆roots K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      (if wn : (W p).Nonempty then f ((W p).min' wn) else g)≤p := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^30 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change b≤p
    by_contra! small
    have eBound : (p+1).factorization 2<32 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z
    · omega
    · have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact (ok p rem).1 z
    · exact (ok p rem).2.1 z
    · exact (not_lt_of_ge (ok p rem).2.2) z
    · exact z vp.1
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆roots K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈O,cap (f (code p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p (sO hp)).two_le))
          (fun p hp => cap_anti (sizes _ (lab p hp)).1 (thresh p hp))
         _ = ∏q∈O.image code,cap (f q) := (prod_image (f:=fun q : ℕ => cap (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,cap p)≤cap g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,cap g := prod_le_prod
           (fun p hp => zero_le_one.trans (one_cap (lempr p (sT hp)).two_le))
           (fun p hp => cap_anti gsize.1 (by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp)))
         _ = cap g^Vt.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈roots K,cap (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,cap p := prod_nonneg (fun p h => zero_le_one.trans (one_cap (lempr p (sT h)).two_le))
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,cap p)*(∏p∈Vt,cap p)=∏p∈H,cap p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈roots K,cap (f q))*cap g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E11BalancedNumeric

open Finset E5RemainderLeaves

private def lowerAt (target : ℚ) : ℚ := target-1/(2:ℚ)^50

private def upperAt (target : ℚ) : ℚ := target+1/(2:ℚ)^50

private structure GenInputs (lo hi : ℚ) (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : lo≤abundance Q
  upper : abundance Q≤hi

private abbrev ComponentInputs (target : ℚ) (Q : Finset ℕ) (v : ℕ) :=
  GenInputs (lowerAt target) (upperAt target) Q v

private abbrev Inputs (Q : Finset ℕ) (v : ℕ) := ComponentInputs (81/64) Q v

private def okP (lo hi : ℚ) (K D J factors : Finset ℕ) (v g z : ℕ) (f : ℕ → ℕ) : Prop :=
  let R := roots K
  let c0 := ∑ p ∈ K, (p + 1).factorization 3
  let t := v - c0
  c0 ≤ v ∧
  (∀ p ∈ J, 2 ≤ p) ∧ (∀ q ∈ R, 2 ≤ f q ∧ f q ≤ 2^30) ∧ (2 ≤ g ∧ g ≤ 2^30) ∧
  (∀ p ∈ smallMersenne, p ∈ K ∨ p ∈ D ∨ p ∈ J ∨ hi < abundance K * (((p : ℚ) + 1) / p)) ∧
  0 < z ∧ hi < abundance K * (((z : ℚ) + 1) / z) ∧
  (∀ W ∈ R.powerset, ∀ c : Fin (t + 1),
    let scale := 3 ^ c.val * (∏ q ∈ W, q)
    let limit := if wn : W.Nonempty then f (W.min' wn) else g
    ∀ e : Fin ((limit / scale).log2 + 1),
      let p := 2 ^ e.val * scale - 1
      limit ≤ p ∨ (W = ∅ ∧ c.val = 0) ∨ p ∈ K ∨ p ∈ D ∨
      (0 < p ∧ p ≤ z) ∨ ∃ d ∈ factors, 1 < d ∧ d < p ∧ d ∣ p) ∧
  abundance K * (((∏ q ∈ R, cap (f q)) * cap g ^ t) * ((∏ p ∈ J, cap p) * (536870912 / 536870908))) < lo

private instance (lo hi : ℚ) (K D J factors : Finset ℕ) (v g z : ℕ) (f : ℕ → ℕ) :
    Decidable (okP lo hi K D J factors v g z f) := by
  unfold okP; dsimp only; infer_instance

theorem L {lo hi : ℚ} {Q K D : Finset ℕ} {v : ℕ} (h : GenInputs lo hi Q v)
    (J factors : Finset ℕ) (g z : ℕ) (f : ℕ → ℕ)
    (ok : okP lo hi K D J factors v g z f := by decide +kernel) :
    Bad Q K D := by
  intro sub ban
  unfold okP at ok
  dsimp only at ok
  rcases ok with ⟨hle, jpos, sz, gs, ms, zp, cut, cert, gap⟩
  set R := roots K
  set t := v - ∑ p ∈ K, (p + 1).factorization 3
  have budget : (∑ p ∈ Q \ K, (p + 1).factorization 3) ≤ t := by
    have dif := sum_sdiff (f := fun p => (p + 1).factorization 3) sub
    have total := h.cost
    omega
  have ready := E5RemainderLeaves.multi_upper (K := K) (D := D) (J := J) (hi := hi) (t := t) (g := g)
    f sub ban h.valid budget h.closed h.unique h.square h.upper jpos sz gs ms (by
      intro W hw c e
      let scale := 3 ^ c.val * (∏ q ∈ W, q)
      let limit := if wn : W.Nonempty then f (W.min' wn) else g
      let endExp := (limit / scale).log2 + 1
      let p := 2 ^ e.val * scale - 1
      simp only [Nat.mul_assoc]
      by_cases inside : e.val < endExp
      · have hc := cert W hw c ⟨e.val, inside⟩
        dsimp only at hc
        rcases hc with a | a | a | a | a | ⟨d, _, above, below, dvd⟩
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
        · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
          apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
          have hz : (0 : ℚ) < z := by exact_mod_cast zp
          have hp : (0 : ℚ) < p := by exact_mod_cast a.1
          apply (div_le_div_iff₀ hz hp).2
          have q : (p : ℚ) ≤ z := by exact_mod_cast a.2
          change ((z : ℚ) + 1) * p ≤ ((p : ℚ) + 1) * z
          nlinarith only [q]
        · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          intro hp
          rcases (Nat.dvd_prime hp).mp dvd with d1 | de <;> omega
      · left
        have hscale : 0 < scale := mul_pos (by positivity) (prod_pos fun q hq =>
          (h.valid q (sub (Finset.mem_of_mem_filter q (Finset.mem_powerset.mp hw hq)))).1.pos)
        have h1 : limit / scale < 2 ^ endExp := by
          simpa [endExp, Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (limit / scale)
        have h2 : limit < 2 ^ endExp * scale := by
          have := Nat.div_add_mod limit scale
          have := Nat.mod_lt limit hscale
          nlinarith
        have h3 : 2 ^ endExp * scale ≤ 2 ^ e.val * scale :=
          Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (by decide) (by omega))
        change limit ≤ 2 ^ e.val * scale - 1
        omega)
  exact (not_lt_of_ge h.lower) (ready.trans_lt gap)

end E11BalancedNumeric

namespace E11NineEighths
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 11 (br 43 (br 191 (L h j3 {3,5,7} 2 390 (k 1742)) (br 257 (L h j3 d6 2 255 (k 551)) (L h j3 d3 383 127 (k 871)))) (br 47 (br 127 (br 751 (br 6007 (L h j3 {2,3,5,7,17,37,41} 2 2645 (k 52316)) (L h j3 {2,3,5,7,17,37} 2 1836 (k 21342))) (br 1033 (L h j3 {3,5,17} 2 1101 (k 6209)) (L h j3 {2,3,5,19,31} 2 532 (k 3723)))) (L h j3 {3,5,11} 2 102 (k 424))) (br 127 (br 131 (L h j3 d5 2 64 (k 266)) (L h j3 d2 191 43 (fun q => if q=127 then 436 else 263))) (L h j3 d1 132 31 (k 131))))) (br 23 (br 31 (br 47 (br 61 (br 367 (br 487 (br 733 (br 131071 (br 137803 (L h j1 {2,3,5,11,23} 2 97970 (k 939710)) (L h j1 {2,3,5,11,17,23} 2 57260 (k 586439))) (L h j1 {2,3,5,17,23} 2 39850 (fun q => if q=47 then 137803 else 591925))) (br 751 (L h j2 {3,5,7,97} 2 17316 (k 155173)) (L h j3 {3,5,7,31} 2 719 (k 5333)))) (br 733 (br 751 (br 1951 (br 6007 (br 15607 (br 499423 (L h j0 {2,3,5,7,1103} 2 1342618 (k 8137115)) (br 524287 (L h j0 {2,3,5,7,59,1103} 2 1190800 (fun q => if q=733 then 8806261 else 9913928)) (L h j0 {3,5,1103} 2 364016 (k 2190045)))) (L h j2 {3,5,17,149} 2 14965 (k 125687))) (br 8191 (br 15607 (L h j2 {3,5,7,17,97} 2 21218 (fun q => if q=8191 then 262111 else 293880)) (br 16381 (L h j2 {3,5,7,17,97,149,181} 2 19937 (fun q => if q=1951 then 249727 else 260130)) (L h j2 {3,5,7,149} 2 8992 (k 86845)))) (L h j2 d11 2 4286 (fun q => if q=1951 then 15607 else 46486)))) (L h j3 {3,5,11,19,37} 2 1340 (fun q => if q=751 then 6007 else 26755))) (L h j3 {2,3,5,31} 2 481 (fun q => if q=61 then 1951 else 5077))) (br 751 (L h j3 {2,3,5,19} 2 473 (fun q => if q=61 then 1951 else 4875)) (L h j3 d6 2 290 (k 1889))))) (br 487 (br 751 (L h j3 {2,3,7,19} 2 359 (fun q => if q=23 then 1471 else 3461)) (L h j3 d7 2 242 (fun q => if q=23 then 1471 else 1609))) (L h j3 d5 2 161 (fun q => if q=47 then 751 else 1237)))) (br 127 (L h j3 {2,3,7,11,13} 2 68 (fun q => if q=23 then 367 else 677)) (L h j3 {2,3,7,11,13} 2 44 (k 271)))) (br 61 (br 127 (br 137 (L h j3 d5 2 82 (fun q => if q=61 then 487 else 518)) (br 191 (L h j3 d10 2 70 (fun q => if q=23 then 367 else if q=61 then 487 else 924)) (L h j3 d0 383 51 (fun q => if q=23 then 367 else 475)))) (br 137 (L h j3 {2,11} 2 49 (k 204)) (L h j3 d0 191 36 (k 243)))) (br 127 (L h j3 d4 191 27 (fun q => if q=23 then 137 else 389)) (L h j3 d3 140 22 (fun q => if q=31 then 140 else 137))))) (L h j4 d7 47 12 (k 121))) (br 31 (br 47 (br 61 (L h j4 d2 184 20 (k 184)) (L h j4 d1 123 14 (k 123))) (br 71 (L h j4 {2} 2 13 (fun q => if q=71 then 87 else 61)) (L h j4 d9 108 11 (k 61)))) (L h j4 d9 40 7 (k 2))))
end E11NineEighths

namespace E11FirstPrime
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4)
    (inc : ({11} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 23 (br 31 (br 43 (br 61 (br 71 (br 127 (br 283 (br 487 (L h j3 {2,3,5,7,11,17,31} 2 131 (fun q => if q=23 then 367 else 4266)) (L h j3 d0 2 103 (fun q => if q=23 then 367 else if q=61 then 1951 else 2068))) (L h j3 d0 2 75 (fun q => if q=23 then 367 else if q=61 then 487 else 1793))) (L h j3 d0 2 47 (fun q => if q=23 then 367 else if q=71 then 283 else 487))) (br 127 (br 137 (br 191 (L h j3 d0 2 67 (fun q => if q=61 then 487 else if q=137 then 547 else 905)) (br 257 (L h j3 d5 2 62 (fun q => if q=61 then 487 else 517)) (L h j3 d0 383 49 (fun q => if q=61 then 487 else if q=137 then 547 else 604)))) (br 191 (br 257 (L h j3 d10 2 54 (fun q => if q=23 then 367 else if q=61 then 487 else 730)) (L h j3 d0 383 45 (fun q => if q=23 then 367 else if q=61 then 487 else if q=127 then 761 else 939))) (br 257 (L h j3 d0 383 42 (fun q => if q=23 then 367 else 487)) (L h j3 d0 383 36 (fun q => if q=23 then 367 else if q=61 then 487 else 581))))) (br 137 (L h j3 d2 191 35 (fun q => if q=43 then 257 else 435)) (br 191 (L h j3 d0 369 33 (fun q => if q=23 then 367 else if q=43 then 257 else 369)) (L h j3 d0 297 28 (fun q => if q=43 then 257 else 297)))))) (br 71 (L h j4 {2,3,5,7,13} 2 26 (fun q => if q=23 then 367 else if q=71 then 283 else 458)) (br 127 (br 137 (L h j3 {2,3,5,11,13} 191 27 (fun q => if q=43 then 257 else 341)) (L h j3 d4 191 22 (fun q => if q=23 then 367 else if q=43 then 257 else 446))) (L h j3 d4 191 19 (fun q => if q=31 then 261 else if q=43 then 257 else 137))))) (br 61 (br 71 (L h j4 d0 2 22 (fun q => if q=71 then 283 else 287)) (br 127 (br 137 (L h j3 d2 191 22 (fun q => if q=11 then 131 else 356)) (L h j3 d0 191 19 (fun q => if q=11 then 131 else if q=23 then 367 else 487))) (L h j3 d0 191 16 (fun q => if q=23 then 137 else if q=61 then 290 else 131)))) (br 71 (L h j4 d3 2 16 (k 181)) (L h j4 d4 191 12 (fun q => if q=23 then 137 else if q=31 then 270 else 131))))) (br 71 (L h j4 d7 2 10 (fun q => if q=11 then 43 else 136)) (L h j4 d3 139 8 (fun q => if q=23 then 137 else 43)))) (br 31 (br 43 (br 53 (L h j4 d1 2 12 (fun q => if q=31 then 61 else 152)) (br 71 (L h j4 d1 191 12 (fun q => if q=31 then 61 else 195)) (br 61 (br 107 (L h j4 d9 2 14 (k 115)) (L h j4 d8 163 12 (k 163))) (L h j4 d1 107 10 (k 185))))) (br 53 (L h j4 d6 2 9 (fun q => if q=31 then 61 else 82)) (br 71 (L h j4 d1 112 9 (fun q => if q=31 then 61 else 112)) (br 61 (L h j4 d2 107 9 (fun q => if q=61 then 152 else 131)) (L h j4 d1 100 8 (k 100)))))) (br 53 (L h j4 d6 2 7 (k 36)) (L h j4 d1 70 6 (k 43))))
end E11FirstPrime

namespace E11SecondPrime
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4)
    (inc : ({11,47} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 31 (br 43 (br 61 (br 71 (L h j4 d2 2 23 (fun q => if q=71 then 283 else 309)) (L h j4 d2 191 17 (fun q => if q=47 then 281 else if q=61 then 431 else 257))) (br 71 (L h j4 d2 2 16 (k 188)) (L h j4 d2 177 13 (k 177)))) (br 71 (L h j4 d1 2 11 (fun q => if q=31 then 61 else 183)) (L h j4 d2 190 9 (fun q => if q=31 then 61 else if q=47 then 190 else 131)))) (L h j4 d2 71 7 (fun q => if q=47 then 232 else 43))
end E11SecondPrime

namespace E11ThirdPrime
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4)
    (inc : ({11,23,47} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 43 (L h j4 d0 191 15 (fun q => if q=23 then 137 else 192)) (L h j4 d3 117 11 (k 117))
end E11ThirdPrime

namespace EvenSourceEleven
private def low : ℚ := 81/64-1/(2:ℚ)^25
private def high : ℚ := 81/64
private abbrev Inputs (Q : Finset ℕ) (v : ℕ) := E11BalancedNumeric.GenInputs low high Q v
end EvenSourceEleven

namespace EvenSourceNine
private def low : ℚ := 9/8-1/(2:ℚ)^19
private def high : ℚ := 9/8
private abbrev Inputs (Q : Finset ℕ) (v : ℕ) := E11BalancedNumeric.GenInputs low high Q v
end EvenSourceNine

namespace ElevenEightFreeEleven25
open Finset E5RemainderLeaves EvenSourceEleven
open E11BalancedNumeric (L)

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3)
    (inc : ({11} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 23 (br 31 (br 43 (br 47 (br 61 (br 127 (br 367 (br 487 (L h j3 {2,3,5,7,17,31} 2 752 (fun q => if q=43 then 5503 else 11418)) (br 733 (br 751 (br 1951 (br 6007 (br 249727 (br 699007 (br 8806261 (L h j0 {2,3,5,7,107} 2 4285543 (fun q => if q=699007 then 22368223 else 35419555)) (L h j0 {2,3,5,7,13} 2 2882689 (fun q => if q=699007 then 22368223 else 26491525))) (br 744727 (L h j0 d0 2 2300304 (k 19815377)) (br 1008607 (L h j0 d11 2 1272212 (k 10595551)) (L h j0 {2,3,5,7,11,13,17,367,1103} 2 562588 (k 5725738))))) (br 252151 (L h j0 {2,3,5,7,11,17,797,967} 2 550662 (fun q => if q=1951 then 3995647 else 4671260)) (br 524287 (br 699007 (br 1048573 (L h j0 {2,3,5,7,173,967,1103} 2 671034 (fun q => if q=1951 then 3995647 else 8344694)) (L h j0 {2,3,5,7,173,967,1103} 2 409179 (fun q => if q=1951 then 3995647 else 4183292))) (br 744727 (br 1048573 (L h j0 {2,3,5,7,11,967} 2 633687 (fun q => if q=1951 then 3995647 else 7644385)) (L h j0 {2,3,5,7,11,359,967} 2 394984 (fun q => if q=1951 then 3995647 else 3999608))) (br 1008607 (L h j0 {2,3,5,7,11,17,277,967} 2 346854 (fun q => if q=127 then 7928863 else if q=1951 then 3995647 else if q=524287 then 1048573 else 20843487)) (L h j0 {2,3,5,7,11,13,17,277,359,367,967,1103} 2 258096 (fun q => if q=1951 then 3995647 else if q=524287 then 1048573 else 5572524))))) (br 699007 (L h j0 {2,3,5,173,967,1103} 2 229817 (k 1851739)) (L h j0 {2,3,5,7,11,19,37,277,359,967,1103} 2 172954 (fun q => if q=43 then 1008607 else if q=127 then 744727 else if q=1951 then 3995647 else 6874752)))))) (br 8191 (br 131071 (L h j1 {2,3,5,7,11,13,17,19,29,37,83,97,149} 2 23510 (fun q => if q=43 then 252151 else if q=127 then 190753 else if q=1951 then 249727 else if q=8191 then 262111 else 1295352)) (L h j1 {2,3,5,7,13,17,19,37,83,97,149} 2 19934 (fun q => if q=43 then 252151 else if q=127 then 190753 else if q=1951 then 249727 else if q=8191 then 262111 else 326228))) (L h j2 {2,3,5,7,11,13,17,19,29,37,67,83,97} 2 5805 (fun q => if q=43 then 252151 else if q=127 then 190753 else if q=1951 then 15607 else 608671)))) (br 5503 (br 6007 (br 8191 (br 15493 (L h j2 {2,3,5,7,17,19,41,43} 2 6671 (fun q => if q=8191 then 16381 else 920872)) (L h j2 {2,3,5,7,11,17,19,37,41,43} 2 4663 (fun q => if q=61 then 31231 else if q=127 then 744727 else if q=8191 then 16381 else 922207))) (L h j2 {2,3,5,11,17,37,41} 2 2971 (fun q => if q=61 then 15493 else 42484))) (L h j3 {2,3,5,7,11,17,37} 2 1987 (fun q => if q=61 then 15493 else 72334))) (br 6007 (L h j3 {2,3,5,7,11,17,19,37,41,67} 2 1929 (fun q => if q=43 then 20983 else if q=61 then 15493 else 196546)) (L h j3 {2,3,5,7,11,17,19,37,67} 2 1460 (fun q => if q=43 then 20983 else if q=61 then 15493 else 30460))))) (L h j3 {2,3,5,11,17,31} 2 495 (fun q => if q=43 then 5503 else if q=47 then 11467 else if q=61 then 1951 else 21154))) (br 751 (br 1951 (L h j3 {2,3,5,17,19,47} 2 650 (fun q => if q=43 then 5503 else if q=751 then 6007 else 10419)) (L h j3 {2,3,5,17,19} 2 487 (fun q => if q=43 then 5503 else 5629))) (L h j3 {2,3,5,7,31} 2 295 (fun q => if q=61 then 1951 else 3828))))) (br 487 (br 751 (L h j3 {2,3,5,7,17,19} 2 367 (fun q => if q=23 then 1471 else if q=43 then 5503 else if q=751 then 6007 else 10038)) (L h j3 {2,3,5,7,11,31} 2 246 (fun q => if q=23 then 1471 else 3299))) (L h j3 {2,3,5,7,11,17} 2 163 (fun q => if q=23 then 1471 else if q=47 then 751 else if q=61 then 1951 else 5073)))) (L h j3 d11 2 71 (fun q => if q=43 then 1370 else if q=47 then 751 else if q=61 then 487 else 367))) (L h j4 d4 2 32 (fun q => if q=23 then 367 else 687))) (br 61 (br 127 (br 137 (L h j3 d0 2 49 (k 408)) (br 191 (L h j3 d0 2 45 (fun q => if q=23 then 367 else if q=61 then 487 else 496)) (L h j3 d0 383 36 (fun q => if q=23 then 367 else if q=43 then 257 else 475)))) (br 137 (L h j3 d2 2 35 (k 219)) (L h j3 d0 191 28 (k 248)))) (br 127 (L h j3 d4 191 22 (fun q => if q=23 then 137 else if q=43 then 257 else 389)) (L h j3 d3 165 19 (fun q => if q=23 then 137 else 165))))) (br 47 (br 61 (L h j4 d0 2 26 (fun q => if q=23 then 367 else 388)) (L h j4 d0 2 18 (k 216))) (br 61 (br 127 (L h j3 d0 191 19 (fun q => if q=11 then 131 else if q=23 then 137 else 420)) (L h j3 d0 144 16 (fun q => if q=23 then 137 else if q=61 then 144 else 131))) (L h j4 d3 142 12 (fun q => if q=23 then 137 else if q=31 then 142 else 131))))) (br 43 (L h j4 d3 47 11 (fun q => if q=43 then 204 else 137)) (L h j4 d1 47 8 (k 85)))) (br 31 (br 43 (br 47 (br 61 (L h j4 d2 191 17 (k 200)) (L h j4 d1 141 13 (k 141))) (br 61 (br 71 (L h j4 d8 2 15 (k 127)) (L h j4 d8 130 12 (k 130))) (L h j4 d1 71 10 (k 187)))) (br 47 (L h j4 d1 128 9 (fun q => if q=31 then 61 else 128)) (br 61 (L h j4 d2 71 9 (fun q => if q=61 then 155 else 131)) (L h j4 d1 71 8 (k 90))))) (L h j4 d1 47 6 (k 43)))
end ElevenEightFreeEleven25

namespace ElevenEightSourceFive25
open Finset E5RemainderLeaves EvenSourceEleven
open E11BalancedNumeric (L)

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3)
    (inc : ({5} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 19 (br 607 (br 6143 (br 7283 (br 524287 (br 1048573 (L h j0 {2,3,5,13,383} 2 454978 (fun q => if q=6143 then 1572607 else 4468612)) (L h j0 {2,3,11,13,383} 2 317300 (fun q => if q=6143 then 1572607 else 2163555))) (L h j0 {3,11,383} 2 197669 (k 795556))) (br 8191 (br 58271 (br 524287 (br 1048447 (L h j0 {3,5,7,29,139} 2 3912242 (fun q => if q=6143 then 25161727 else if q=524287 then 16777183 else 154354337)) (br 1048573 (L h j0 {3,5,7,1531} 2 3910489 (fun q => if q=6143 then 25161727 else 41311351)) (br 1572607 (L h j0 {3,5,7,389,761} 2 1743640 (k 14746154)) (L h j0 {3,5,7,389} 2 826856 (k 6788861))))) (br 1048447 (br 1572607 (L h j0 {2,3,5,389,761} 2 654847 (fun q => if q=1048447 then 2096893 else 7376243)) (L h j0 d1 2 462329 (fun q => if q=1048447 then 2096893 else 3395102))) (L h j0 {3,5,11} 2 320846 (fun q => if q=6143 then 1572607 else 2205099)))) (br 131071 (br 196583 (L h j1 d4 2 132248 (fun q => if q=6143 then 1572607 else 2454992)) (br 262111 (br 524221 (br 524287 (br 786431 (br 1048573 (L h j0 {2,3,5,7,11,13,17,29,41} 2 358034 (fun q => if q=6143 then 1572607 else if q=131071 then 4194271 else 7894166)) (L h j0 {2,3,5,7,11,13,17} 2 266901 (fun q => if q=6143 then 1572607 else 4091780))) (L h j0 {2,3,5,7,11,13,17,29,41,71,241} 15459603 199271 (fun q => if q=6143 then 1572607 else if q=131071 then 4194271 else if q=524221 then 15459603 else if q=524287 then 1048573 else 1864703))) (L h j0 d12 786431 144391 (fun q => if q=607 then 1864703 else if q=6143 then 1572607 else 1992876))) (br 524287 (br 786431 (L h j0 d4 2 176856 (fun q => if q=6143 then 1572607 else if q=524287 then 1048573 else 3273108)) (L h j0 d12 2270002 144386 (fun q => if q=607 then 1864703 else if q=6143 then 1572607 else if q=524287 then 1048573 else 2270002))) (L h j0 d12 786431 113208 (k 1278146)))) (L h j1 {2,3,5,7,11,13,17,19,71,197,227,241,379,421} 786431 79061 (fun q => if q=8191 then 1048447 else 1378692)))) (L h j1 {3,5,7,11,17,71,197,227,241,379,421} 786431 49314 (fun q => if q=8191 then 196583 else 1076676)))) (br 19423 (br 24571 (L h j2 {2,3,5,7,23,157,197,421} 287616 19930 (fun q => if q=24571 then 287616 else 116537)) (br 36857 (L h j2 d1 2 15688 (k 89615)) (L h j2 {2,3,5,11,23} 83604 11004 (k 83604)))) (L h j2 {2,3,5,7,11,23,197,421} 265541 7024 (fun q => if q=6143 then 24571 else 58271))))) (br 7283 (br 8191 (br 29131 (br 131071 (br 524287 (br 786431 (br 4194271 (L h j0 {2,3,5,7,67,1531} 2 2624896 (fun q => if q=524287 then 16777183 else if q=4194271 then 33554167 else 35056037)) (L h j0 {3,5,7,67,71,1531} 2 1614497 (fun q => if q=524287 then 16777183 else 17051023))) (br 1048447 (br 2096893 (br 3145721 (L h j0 {3,5,7,19,67,71,1889} 2 7023703 (fun q => if q=131071 then 67108351 else 73552501)) (br 4194271 (br 12581357 (br 16777183 (br 33554167 (L h j0 {2,3,5,7,13,17,19,61,1889} 2 18883350 (k 364321824)) (L h j0 {2,3,5,19,61,67,229,1889} 2 12083239 (k 154556027))) (L h j0 {2,3,5,7,61,67,1889} 2 7024246 (fun q => if q=4194271 then 33554167 else 115917816))) (br 16777183 (L h j0 {2,3,5,7,11,13,17,19,23,31,67,1889,6563} 115896176 6163633 (fun q => if q=4194271 then 33554167 else if q=16777183 then 100663097 else 115896176)) (L h j0 {2,3,5,7,11,13,19,23,31,47,61,67,1889,6563} 60955405 4507616 (fun q => if q=4194271 then 33554167 else 60955405)))) (L h j0 {2,3,5,7,11,13,19,23,31,47,61,67,71,233,1873} 39710342 2172650 (fun q => if q=524287 then 16777183 else if q=2096893 then 12581357 else 39710342)))) (br 3145721 (L h j0 {2,3,5,7,19,29,67} 2 1614801 (fun q => if q=131071 then 4194271 else 53844514)) (br 4194271 (L h j0 {2,3,5,7,11,13,19,23,31,47,61,67,71} 26018583 1431141 (fun q => if q=524287 then 16777183 else if q=1048447 then 6290681 else 26018583)) (L h j0 {2,3,5,7,11,13,23,47,61,71,1873} 13600022 1067049 (fun q => if q=1048447 then 6290681 else 13600022))))) (br 1048573 (L h j0 {2,3,5,7,11,13,19,23,31,61,67,71,787,1201,1531,6563} 53789336 1066919 (fun q => if q=131071 then 4194271 else if q=1048573 then 6291437 else 53789336)) (L h j0 {2,3,5,7,11,13,19,23,61,71} 8028572 528833 (fun q => if q=131071 then 4194271 else if q=524287 then 3145721 else 8028572))))) (br 786431 (L h j0 {2,3,5,7,13,67} 2 395766 (fun q => if q=8191 then 1048447 else if q=131071 then 4194271 else 35933790)) (L h j0 {2,3,5,7,11,13,17,19,71} 3226287 263274 (fun q => if q=8191 then 1048447 else 3226287)))) (br 196583 (L h j1 {2,3,7,13,241} 2 157707 (k 1603124)) (br 262111 (br 524221 (br 524287 (br 786431 (L h j0 {2,3,7,13,17,41} 2 395874 (fun q => if q=524287 then 1048573 else 10209320)) (L h j0 {2,3,5,11,13,17,19,71} 3227082 263322 (fun q => if q=524287 then 1048573 else 3227082))) (L h j0 {2,3,5,13,17,19,241,421} 786431 175285 (k 1277615))) (L h j1 {2,3,5,7,11,13,17,19,241,421} 786431 131361 (k 3268720))) (L h j1 {3,5,17,19,197,227,241,421} 786431 87505 (k 793826))))) (L h j2 {2,3,5,7,19,23,37,103,197,227,421} 242772 21855 (fun q => if q=8191 then 196583 else 242772))) (L h j2 d2 26895 5957 (k 26895))) (br 8191 (br 16381 (br 19423 (br 73727 (L h j2 {2,3,5,7,181} 2 17555 (fun q => if q=19423 then 155383 else 160106)) (L h j2 {2,3,5,7,23,181,191,197} 175150 14179 (fun q => if q=19423 then 116537 else 175150))) (br 21851 (L h j2 {2,3,181} 2 13115 (k 70005)) (L h j2 {2,3,5,7,11,23,181,191} 73727 8195 (fun q => if q=16381 then 139609 else 58271)))) (br 19423 (L h j2 {2,3,5,7,11,23,191} 71135 7600 (k 71135)) (L h j2 {2,3,5,7,11,23,191,227} 73727 5462 (fun q => if q=8191 then 110111 else 21851)))) (L h j2 {2,3,5,7,11,17} 21852 3276 (k 19423))))) (br 683 (br 2731 (L h j2 {3} 2 8191 (k 19426)) (L h j3 {3} 2 2047 (k 8894))) (br 911 (br 3643 (br 6143 (L h j3 d1 2 2398 (fun q => if q=6143 then 24571 else 27693)) (L h j3 {2,5,11,37} 12643 1724 (k 12643))) (L h j3 {2,3,5,37} 6143 1170 (k 7540))) (br 1151 (L h j3 d5 2 923 (fun q => if q=1151 then 4603 else 5195)) (br 1367 (L h j3 {2} 2 819 (k 2091)) (br 1823 (L h j3 {2,5,13,37} 3511 712 (k 3511)) (L h j3 {3,5,7,11,13,37} 3555 511 (k 3555)))))))) (br 29 (br 127 (br 173 (L h j3 {3,11} 2 173 (fun q => if q=173 then 691 else 776)) (br 191 (L h j3 d0 2 158 (fun q => if q=29 then 463 else 2361)) (br 347 (L h j3 {2,11} 2 115 (k 479)) (br 383 (L h j3 d2 2 111 (fun q => if q=29 then 463 else 929)) (L h j3 d2 579 86 (fun q => if q=127 then 579 else 463)))))) (br 173 (L h j3 ∅ 2 73 (k 151)) (L h j3 d1 191 51 (k 233)))) (br 59 (L h j4 d1 191 26 (k 201)) (br 71 (br 79 (br 127 (br 157 (br 283 (L h j3 d2 2 111 (fun q => if q=157 then 313 else 1735)) (L h j3 d5 2 79 (fun q => if q=157 then 313 else 686))) (L h j3 d5 2 52 (fun q => if q=71 then 283 else 348))) (L h j3 d6 2 36 (k 152))) (L h j4 d6 2 24 (k 173))) (br 79 (br 127 (br 157 (br 191 (L h j3 d2 383 46 (fun q => if q=157 then 313 else 427)) (L h j3 {2,5,7,11} 306 37 (k 306))) (L h j3 d2 191 29 (k 345))) (L h j3 d8 149 24 (k 149))) (br 89 (L h j4 ∅ 2 23 (k 77)) (L h j4 d0 162 18 (k 162)))))))
end ElevenEightSourceFive25

namespace ElevenEightSourceNine19
open Finset E5RemainderLeaves EvenSourceNine
open E11BalancedNumeric (L)

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 1)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  revert inc ban; change Bad Q _ _
  exact br 11 (br 43 (L h j3 {3} 2 127 (k 267)) (L h j4 {3} 2 31 (k 136))) (br 23 (br 31 (br 61 (L h j4 d10 2 36 (k 358)) (L h j4 d7 2 22 (k 146))) (L h j4 {2} 2 12 (k 34))) (br 31 (br 47 (L h j4 d6 2 14 (fun q => if q=47 then 124 else 61)) (L h j4 {2} 58 11 (k 58))) (L h j4 ∅ 20 7 (k 2))))
end ElevenEightSourceNine19

namespace EvenGap

open Finset E5RemainderLeaves

theorem wide_forbidden {Q : Finset ℕ} {T : Fin 2→Finset ℕ} {v : Fin 2→ℕ}
    (h : WideLayout Q T v) : False := by
  classical
  obtain ⟨hQ,five,eleven,fixed,sub,part,closed,unique,square,sumv,spend,choice,bound⟩:=h
  let A (i : Fin 2) := abundance (T i)
  let W (i : Fin 2) := ∑q∈T i,(q+1).factorization 3
  change ∀i,(rate (v i)-1/(2:ℚ)^25≤A i ∧ A i≤rate (v i)+1/(2:ℚ)^50) ∧
    (i=0 → A i≤rate (v i)) ∧ (i=1 → rate (v i)-1/(2:ℚ)^50≤A i) at bound
  have sum : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have indices (i : Fin 2) : i=0 ∨ i=1 := by omega
  have both {i j : Fin 2} (sep : i≠j) : v i+v j=8 := by
    rcases indices i with rfl|rfl <;> rcases indices j with rfl|rfl <;> omega
  have ordinary (i : Fin 2) (q : ℕ) (hq : q∈T i) := hQ q (sub i hq)
  have uniq (i : Fin 2) (q : ℕ) (hq : q∈T i) (p : ℕ) (hp : p∈T i) (r : ℕ) (hr : r∈T i) :=
    unique q (sub i hq) p (sub i hp) r (sub i hr)
  have incA (i : Fin 2) {S : Finset ℕ} (inc : S⊆T i) : abundance S≤A i := by
    have one (q : ℕ) (hq : q∈T i) : (1:ℚ)≤((q:ℚ)+1)/q :=
      (one_le_div (show (0:ℚ)<q by exact_mod_cast (ordinary i q hq).1.pos)).2 (by linarith)
    exact prod_le_prod_of_subset_of_one_le inc (fun q h => zero_le_one.trans (one q (inc h)))
      (fun q h _ => one q h)
  have separate {i j : Fin 2} (diff : i≠j) {q : ℕ} (hi : q∈T i) : q∉T j := by
    intro hj
    exact diff ((part q (sub i hi)).unique hi hj)
  have across {q : ℕ} (hq : q∈Q) (away : q∉T 0) : q∈T 1 := by
    obtain ⟨i,hi,_⟩ := part q hq
    rcases indices i with rfl|rfl
    · exact False.elim (away hi)
    · exact hi
  have cost (i : Fin 2) : W i≤v i := by
    have h:=spend i
    change W i+_≤v i at h
    omega
  have cost0 : W 0+1≤v 0 := by simpa [W] using spend 0
  have bans (i : Fin 2) : Disjoint (T i) ({3,7,17,67,83,331,661}:Finset ℕ) :=
    disjoint_left.mpr (fun _ h => disjoint_left.mp fixed (sub i h))
  have abFive : abundance {5}=6/5 := by decide +kernel
  have abEleven : abundance {11}=12/11 := by decide +kernel
  have abBoth : abundance {5,11}=72/55 := by decide +kernel
  have nineteen (i : Fin 2) (hc : v i=1) : False := by
    have atI (q : ℕ) (qh : q∈Q) (ql : 12/11≤abundance {q}) : q∈T i := by
      by_contra outside
      obtain ⟨j,qj,_⟩:=part q qh
      have diff : i≠j := by rintro rfl; exact outside qj
      have g7 : v j=7 := by have s := both diff; omega
      have hL := ql.trans (incA j (show ({q}:Finset ℕ)⊆T j by simpa using qj))
      have hU := (bound j).1.2
      rw [g7] at hU
      norm_num [rate] at hU
      linarith
    have f := atI 5 five (by rw [abFive]; norm_num)
    have e := atI 11 eleven (by rw [abEleven])
    have take : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have two := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) take
      (fun _ _ _ => Nat.zero_le _)
    rw [show (∑p∈({5,11}:Finset ℕ),(p+1).factorization 3)=2 by decide +kernel] at two
    change 2≤W i at two
    have c := cost i
    omega
  have lowTwo (i : Fin 2) (hc : v i=2) : False := by
    have winHi : A i≤9/8+1/(2:ℚ)^50 := by simpa [rate,hc] using (bound i).1.2
    have awayFive : 5∉T i := by
      intro h5
      have h := incA i (show ({5}:Finset ℕ)⊆T i by simpa using h5)
      rw [abFive] at h
      linarith [winHi]
    have wc : W i≤2 := (cost i).trans hc.le
    by_cases z : i=0
    · subst i
      have costOne : W 0≤1 := by
        have step:=spend 0
        change W 0+1≤v 0 at step
        omega
      have lo : EvenSourceNine.low≤A 0 := by
        have near : 9/8-1/(2:ℚ)^25≤A 0 := by simpa [rate,hc] using (bound 0).1.1
        exact (by norm_num [EvenSourceNine.low] : EvenSourceNine.low≤9/8-1/(2:ℚ)^25).trans near
      have hi : A 0≤EvenSourceNine.high := by simpa [rate,EvenSourceNine.high,hc] using (bound 0).2.1 rfl
      have inputs : EvenSourceNine.Inputs (T 0) 1 := ⟨ordinary 0,costOne,closed 0,uniq 0,square 0,lo,hi⟩
      apply ElevenEightSourceNine19.exclusion inputs (empty_subset _)
      rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
      exact disjoint_insert_right.mpr ⟨awayFive,bans 0⟩
    have tab : i=1 := by omega
    have win : (9/8-1/(2:ℚ)^50)≤A i ∧ A i≤9/8+1/(2:ℚ)^50 :=
      ⟨by simpa [rate,hc] using (bound i).2.2 tab,winHi⟩
    have inpNine : E11BalancedNumeric.ComponentInputs (9/8) (T i) 2 :=
      ⟨ordinary i,wc,closed i,uniq i,square i,win.1,win.2⟩
    apply E11NineEighths.exclusion inpNine (Finset.empty_subset _)
    rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨awayFive,bans i⟩
  have v4 (i : Fin 2) : v i=4 := by
    have atLeast (x : ℕ) (c : x=1 ∨ x=2 ∨ x=4 ∨ x=6 ∨ x=7) (n1 : x≠1) (n2 : x≠2) : 4≤x := by
      rcases c with bad|bad|eq|eq|eq
      · exact False.elim (n1 bad)
      · exact False.elim (n2 bad)
      · omega
      · omega
      · omega
    have lo0 := atLeast (v 0) (choice 0) (nineteen 0) (lowTwo 0)
    have lo1 := atLeast (v 1) (choice 1) (nineteen 1) (lowTwo 1)
    have z0 : v 0=4 := by omega
    have z1 : v 1=4 := by omega
    rcases indices i with rfl|rfl
    · exact z0
    · exact z1
  have inp (i : Fin 2) (it : i=1) (u : ℕ) (wc : W i≤u) : E11BalancedNumeric.Inputs (T i) u := by
    have win := And.intro ((bound i).2.2 it) ((bound i).1.2)
    rw [v4] at win
    exact ⟨ordinary i,wc,closed i,uniq i,square i,by simpa [rate,E11BalancedNumeric.lowerAt,A] using win.1,
      by simpa [rate,E11BalancedNumeric.upperAt,A] using win.2⟩
  have cannotShare (i : Fin 2) (e : 11∈T i) : 5∉T i := by
    intro f
    have s : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have bothA := incA i s
    rw [abBoth] at bothA
    have upper := (bound i).1.2
    rw [v4] at upper
    norm_num [rate] at upper
    linarith
  let D : Finset ℕ := insert 5 {3,7,17,67,83,331,661}
  have tested (i : Fin 2) (it : i=1) (ee : 11∈T i) (w4 : W i≤4) :
      23∈T i ∧ 31∈T i ∧ 47∈T i := by
    have d : Disjoint (T i) D := disjoint_insert_right.mpr ⟨cannotShare i ee,bans i⟩
    have force (q : ℕ) (reject : Disjoint (T i) (insert q D) → False) : q∈T i := by
      by_contra outside
      exact reject (disjoint_insert_right.mpr ⟨outside,d⟩)
    have p47 : 47∈T i := force 47 (fun h => E11FirstPrime.exclusion (inp i it 4 w4)
      (by simp [ee]) (by
        rwa [show ({3,5,7,17,47,67,83,331,661} : Finset ℕ)=insert 47 D by decide]))
    have p23 : 23∈T i := force 23 (fun h => E11SecondPrime.exclusion (inp i it 4 w4)
      (by simp [Finset.insert_subset_iff,ee,p47]) (by
        rwa [show ({3,5,7,17,23,67,83,331,661} : Finset ℕ)=insert 23 D by decide]))
    have p31 : 31∈T i := force 31 (fun h => E11ThirdPrime.exclusion (inp i it 4 w4)
      (by simp [Finset.insert_subset_iff,ee,p47,p23]) (by
        rwa [show ({3,5,7,17,31,67,83,331,661} : Finset ℕ)=insert 31 D by decide]))
    exact ⟨p23,p31,p47⟩
  have thr : W 0≤3 := by have h:=v4 0; omega
  have four : W 1≤4 := (cost 1).trans (v4 1).le
  have hi0 : A 0≤EvenSourceEleven.high := by
    simpa [rate,v4 0,EvenSourceEleven.high] using (bound 0).2.1 rfl
  have lo0 : EvenSourceEleven.low≤A 0 := by
    simpa [rate,v4 0,EvenSourceEleven.low] using (bound 0).1.1
  have reduced : EvenSourceEleven.Inputs (T 0) 3 := ⟨ordinary 0,thr,closed 0,uniq 0,square 0,lo0,hi0⟩
  have bz : 11∉T 0 := by
    intro ee
    apply ElevenEightFreeEleven25.exclusion reduced (by simpa using ee)
    rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨cannotShare 0 ee,bans 0⟩
  have e1 := across eleven bz
  have no51 := cannotShare 1 e1
  have f0 : 5∈T 0 := by
    by_contra missing
    exact no51 (across five missing)
  obtain ⟨h23,h31,h47⟩ := tested 1 rfl e1 four
  apply ElevenEightSourceFive25.exclusion reduced (by simpa using f0)
  rw [show ({3,7,11,17,23,31,47,67,83,331,661}:Finset ℕ)=
    insert 47 (insert 31 (insert 23 (insert 11 {3,7,17,67,83,331,661}))) by decide]
  exact disjoint_insert_right.mpr ⟨separate (by decide : (1:Fin 2)≠0) h47,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h31,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h23,disjoint_insert_right.mpr ⟨bz,bans 0⟩⟩⟩⟩

end EvenGap

end EvenE11Adapt

end E11HighLevelProof

namespace OMA.Fermat37Proof
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1 (dvd_two_pow_two_pow_add_one)
theorem prime_139837 : Nat.Prime 139837 := by
  refine lucas_primality 139837 (2 : ZMod 139837) ?_ (fun p hp hd => ?_)
  · rw [show 139837 - 1 = 139836 from by norm_num]
    reduce_mod_char
  · rw [show 139837 - 1 = [2 ^ 2, 3 ^ 1, 43 ^ 1, 271 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 2 = 69918 from by norm_num]
      have h : (2 : ZMod 139837) ^ 69918 = ((139836 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 3 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 3 = 46612 from by norm_num]
      have h : (2 : ZMod 139837) ^ 46612 = ((70733 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 43 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 43 = 3252 from by norm_num]
      have h : (2 : ZMod 139837) ^ 3252 = ((116211 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 271 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 271 = 516 from by norm_num]
      have h : (2 : ZMod 139837) ^ 516 = ((79773 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem prime_21534899 : Nat.Prime 21534899 := by
  refine lucas_primality 21534899 (2 : ZMod 21534899) ?_ (fun p hp hd => ?_)
  · rw [show 21534899 - 1 = 21534898 from by norm_num]
    reduce_mod_char
  · rw [show 21534899 - 1 = [2 ^ 1, 7 ^ 1, 11 ^ 1, 139837 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 2 = 10767449 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 10767449 = ((21534898 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 7 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 7 = 3076414 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 3076414 = ((9529529 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 11 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 11 = 1957718 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 1957718 = ((15642970 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 139837 :=
        (Nat.prime_dvd_prime_iff_eq hp prime_139837).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 139837 = 154 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 154 = ((20516640 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem prime_43069799 : Nat.Prime 43069799 := by
  refine lucas_primality 43069799 (11 : ZMod 43069799) ?_ (fun p hp hd => ?_)
  · rw [show 43069799 - 1 = 43069798 from by norm_num]
    reduce_mod_char
  · rw [show 43069799 - 1 = [2 ^ 1, 21534899 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (43069799 - 1) / 2 = 21534899 from by norm_num]
      have h : (11 : ZMod 43069799) ^ 21534899 = ((43069798 : ℕ) : ZMod 43069799) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 21534899 :=
        (Nat.prime_dvd_prime_iff_eq hp prime_21534899).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (43069799 - 1) / 21534899 = 2 from by norm_num]
      have h : (11 : ZMod 43069799) ^ 2 = ((121 : ℕ) : ZMod 43069799) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem prime_701179711390136401921 : Nat.Prime 701179711390136401921 := by
  refine lucas_primality 701179711390136401921 (37 : ZMod 701179711390136401921) ?_ (fun p hp hd => ?_)
  · rw [show 701179711390136401921 - 1 = 701179711390136401920 from by norm_num]
    reduce_mod_char
  · rw [show 701179711390136401921 - 1 = [2 ^ 39, 3 ^ 2, 5 ^ 1, 7 ^ 1, 67 ^ 1, 223 ^ 1, 271 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 2 = 350589855695068200960 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 350589855695068200960 = ((701179711390136401920 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 3 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 3 = 233726570463378800640 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 233726570463378800640 = ((200500914508516700030 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 5 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 5 = 140235942278027280384 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 140235942278027280384 = ((4753412749494776899 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 7 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 7 = 100168530198590914560 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 100168530198590914560 = ((569851794046179248588 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 67 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 67 = 10465368826718453760 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 10465368826718453760 = ((329653817192780855444 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 223 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 223 = 3144303638520791040 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 3144303638520791040 = ((554322163265827784325 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 271 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 271 = 2587379008819691520 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 2587379008819691520 = ((565213432032801177579 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem fermat37_factor : 701179711390136401921 ∣ 2 ^ (2 ^ 37 : ℕ) + 1 := by
  apply dvd_two_pow_two_pow_add_one (by norm_num)
  rw [show (2 : ℕ) ^ 37 = 137438953472 by norm_num,
    show 701179711390136401921 - 1 = 701179711390136401920 from by norm_num]
  push_cast
  reduce_mod_char

theorem fermat37_impossible {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 ^ 38 = 2 ^ 37) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hF : 2 ^ (2 ^ 37 : ℕ) + 1 ∣ 2 ^ m + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by simpa using hm)
  have hq : 701179711390136401921 ∈ P :=
    S2 _ prime_701179711390136401921 (by norm_num) (by simp) (fermat37_factor.trans hF)
  have hp : 43069799 ∈ P :=
    S1 _ prime_43069799 (by norm_num) (by simp) _ hq (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (by simp) 43069799 hp (by norm_num)

theorem unitary_residue37_impossible {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (h37 : padicValNat 2 n % 2 ^ 38 = 2 ^ 37) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  exact fermat37_impossible hP E h37

end OMA.Fermat37Proof

namespace OMA.ElevenHighResidues

open E11HighLevelProof

theorem power_of_two_of_high_residue {n k : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (hk : 20 ≤ k)
    (hindex : ¬ Nat.Prime (2 ^ k + 1))
    (hm : padicValNat 2 n % 2 ^ (k + 1) = 2 ^ k) :
    padicValNat 2 n = 2 ^ k := by
  let a := padicValNat 2 n
  let u := 2 * (a / (2 ^ (k + 1))) + 1
  have hu : Odd u := ⟨_, rfl⟩
  have ha : a = 2 ^ k * u := by
    calc
      a = 2 ^ (k + 1) * (a / (2 ^ (k + 1))) + a % (2 ^ (k + 1)) :=
        (Nat.div_add_mod a (2 ^ (k + 1))).symm
      _ = 2 ^ k * u := by
        rw [show a % (2 ^ (k + 1)) = 2 ^ k from hm]
        simp only [u, pow_succ]
        ring
  by_cases hu1 : u = 1
  · simpa [hu1] using ha
  have hu2 : 2 ≤ u := by have := hu.pos; omega
  have hfive := ElevenLeaves.five_dvd_unitary n hn rep he
  obtain ⟨Q, val, eq, five, ban, div⟩ := E11HighOrders.stripped_data hn rep he hfive
  have hlarge : 55 ≤ 2 ^ k :=
    (by decide : 55 ≤ 2 ^ 20).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hdiv : 2 ^ 20 ∣ 2 ^ k := pow_dvd_pow 2 hk
  have hleaf : 2 ^ (2 ^ k + 1) - 1 ∈ Q := by
    by_contra habsent
    apply E11HighGeom.split_trigger
      (fun _ _ _ g => EvenE11Adapt.EvenGap.wide_forbidden g)
      val eq five ban hlarge hdiv hu hu2 ha
    intro c hc T sub roots inc
    exact Or.inl (fun h => habsent (sub h))
  have hp : (mersenne (2 ^ k + 1)).Prime := (val _ hleaf).1
  exact (hindex hp.of_mersenne).elim

end OMA.ElevenHighResidues

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2.H2 := by
  refine ⟨2 ^ 35, ?_⟩
  intro n hn rep he hm
  rcases hm with h33 | h34 | h35 | h37
  · have hindex : ¬ Nat.Prime (2 ^ 33 + 1) :=
      Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
    rw [OMA.ElevenHighResidues.power_of_two_of_high_residue hn rep he (by decide) hindex h33]
    norm_num
  · have hindex : ¬ Nat.Prime (2 ^ 34 + 1) :=
      Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
    rw [OMA.ElevenHighResidues.power_of_two_of_high_residue hn rep he (by decide) hindex h34]
    norm_num
  · have hindex : ¬ Nat.Prime (2 ^ 35 + 1) :=
      Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
    rw [OMA.ElevenHighResidues.power_of_two_of_high_residue hn rep he (by decide) hindex h35]
  · exact (OMA.Fermat37Proof.unitary_residue37_impossible hn rep he h37).elim
