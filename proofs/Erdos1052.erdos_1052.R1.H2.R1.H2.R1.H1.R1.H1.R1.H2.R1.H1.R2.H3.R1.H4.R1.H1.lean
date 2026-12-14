import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1

/-! # Ordinary divisibility failures and shared repeated suppliers

In the 19423 branch an ordinary prime that receives a repeated prime
exclusively can be charged to that repeated prime exactly once. All other
recipients are counted by the shared-supplier term. The physical
normalization also bounds the repeated support, controls the least
ordinary prime and resolves every bounded ordinary support. -/

noncomputable section

/- The positive 19423 alternative of #59037.H4. In addition to the two small
ordinary-support and mass lemmas from the parent reductions (SimpleMass,
Large128Tools, Large128SmallSupport, OddMass, SupportCount), this source
contains the two-prime exclusion, the injective repeated-set bound, and
the options for the smallest remaining prime. All numeric tests are kernel checked. -/


noncomputable section
/- # Products of the simple prime factors in the eightfold dyadic branch -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

noncomputable def fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

noncomputable def weight (p : ℕ) : ℚ := (1 + (p : ℚ)) / p

theorem product_simple_le_two {n : ℕ} (hn : IsUnitaryPerfect n) {X : Finset ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  let W : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have hW (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ W p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    apply (le_div_iff₀ (pow_pos hp0 _)).2
    simp
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have bal : ∏ p ∈ n.primeFactors, W p = 2 := by
    dsimp [W]
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ 2 (by exact_mod_cast hn0)
  have sub : X ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hx p hp).1, (hx p hp).2.1, hn0⟩
  calc
    ∏ p ∈ X, weight p = ∏ p ∈ X, W p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [W, weight, (hx p hp).2.2]
    _ ≤ ∏ p ∈ n.primeFactors, W p := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => le_trans zero_le_one (hW p (sub hp))) (fun p hp _ => hW p hp)
    _ = 2 := bal

theorem small_simple {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q)
    (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n) (hsmall : p < 25000) :
    n.factorization p = 1 := by
  have h0 : n ≠ 0 := hn.2.ne'
  have hpos := hp.factorization_pos_of_dvd h0 hd
  have hlt : ¬ 2 ≤ n.factorization p := by
    intro h
    exact (Nat.not_le_of_gt hsmall) (hmin p ((hS p).2 ⟨hp, hne,
      (hp.pow_dvd_iff_le_factorization h0).2 h⟩))
  omega

theorem fixed_divides {n : ℕ} (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h3967 : 3967 ∣ n) (h8191 : 8191 ∣ n) : ∀ p ∈ fixed, p ∣ n := by
  intro p hp
  simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem extra_product {n : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ p ∈ fixed, p ∣ n)
    (hdis : Disjoint fixed X)
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 4398379319617 / 4398046511104 := by
  have cert : ∀ p ∈ fixed, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have eval : ∏ p ∈ fixed, weight p = 8796093022208 / 4398379319617 := by decide +kernel
  have all_simple : ∀ p ∈ fixed ∪ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hf | he
    · obtain ⟨hpr, hodd, hlt⟩ := cert p hf
      exact ⟨hpr, hfixed p hf, small_simple hn hS hmin hpr hodd (hfixed p hf) hlt⟩
    · exact hx p he
  have h := product_simple_le_two hn all_simple
  rw [Finset.prod_union hdis, eval] at h
  linarith

theorem linear_count {X : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hx : ∀ p ∈ X, 0 < p ∧ p ≤ y) :
    1 + (X.card : ℚ) / y ≤ ∏ p ∈ X, weight p := by
  classical
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have hs := hx p (Finset.mem_insert_self _ _)
    have hpq : (0 : ℚ) < p := by exact_mod_cast hs.1
    have hpy : (p : ℚ) ≤ y := by exact_mod_cast hs.2
    have hw : 1 + 1 / (y : ℚ) ≤ weight p := by
      unfold weight
      field_simp
      linarith
    have htail := ih (fun r hr => hx r (Finset.mem_insert_of_mem hr))
    have hcard : (0 : ℚ) ≤ X.card := by positivity
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (1 + 1 / (y : ℚ)) * (1 + (X.card : ℚ) / y) := by
        field_simp
        nlinarith
      _ ≤ weight p * ∏ r ∈ X, weight r :=
        mul_le_mul hw htail (by positivity) (by unfold weight; positivity)

theorem count_bound {n y : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ p ∈ fixed, p ∣ n)
    (hdis : Disjoint fixed X) (hy : 0 < y)
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ p ≤ y) :
    4398046511104 * X.card ≤ 332808513 * y := by
  have h := extra_product hn hS hmin hfixed hdis
    (fun p hp => ⟨(hx p hp).1, (hx p hp).2.1, (hx p hp).2.2.1⟩)
  have hl := linear_count hy (fun p hp => ⟨(hx p hp).1.pos, (hx p hp).2.2.2⟩)
  have hrat := le_trans hl h
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  have result : (4398046511104 : ℚ) * X.card ≤ 332808513 * y := by
    field_simp at hrat
    linarith
  exact_mod_cast result

theorem prime_gap {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n) (hout : p ∉ fixed) :
    13215 ≤ p := by
  by_contra! hsmall
  have hs := small_simple hn hS hmin hp hne hd (by omega)
  have dis : Disjoint fixed {p} := Finset.disjoint_singleton_right.mpr hout
  have h := count_bound (X := {p}) hn hS hmin hfixed dis hp.pos
    (by simpa only [Finset.mem_singleton, forall_eq] using
      (show p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ p ≤ p from ⟨hp, hd, hs, le_rfl⟩))
  simp only [Finset.card_singleton, Nat.mul_one] at h
  omega

theorem at_most_one {n : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (hdis : Disjoint fixed X) (hx : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p < 25000) :
    X.card ≤ 1 := by
  have h := count_bound (y := 24999) hn hS hmin hfixed hdis (by decide)
    (fun p hp => by
      obtain ⟨pr, ne, dvd, lt⟩ := hx p hp
      exact ⟨pr, dvd, small_simple hn hS hmin pr ne dvd lt, by omega⟩)
  omega

end OMA.Large128.Mass
end

noncomputable section
/- Prime-power components and collisions in a unitary-perfect number. -/
namespace OMA.ElevenIndexPairs
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem component {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (qp : q.Prime) (q2 : q≠2)
    (div : q∣1+p^n.factorization p) : q∣n := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
  have all : q∣2*n := prod_eq_two_mul h ▸
    div.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  exact (qp.dvd_mul.mp all).resolve_left (fun x => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp x))

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (sp : s.Prime) (sn : s∣n) (distinct : p≠s)
    (cp : c.Prime) (c2 : c≠2)
    (dc : c∣1+p^n.factorization p) (ds : c∣1+s^n.factorization s) : c^2∣n := by
  have sub : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair distinct,prod_eq_two_mul h] at two
  have sq : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

end OMA.ElevenIndexPairs
end

noncomputable section
/- Classification of the possible small simple prime divisors in branch #44122.H3. -/
namespace OMA.Large128.LowSupport

open Finset Mass
open OMA.ElevenIndexPairs (component collision)

private noncomputable def free : Finset ℕ := {223,607,3967,8191,16381,19423}
private noncomputable def saturated : Finset ℕ := {3,5,7,19,31}

private theorem half_bound {r c : ℕ} (rp : r.Prime) (r2 : r≠2) (cp : c.Prime)
    (c2 : c≠2) (div : c∣r+1) : 2*c≤r+1 := by
  have even : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have cop : (2:ℕ).Coprime c :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun d =>
      c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp d).symm)
  exact Nat.le_of_dvd (Nat.succ_pos _) (cop.mul_dvd_of_dvd_of_dvd even div)

private theorem possibilities : ∀ k : Fin 16, ∀v∈insert 1 free,
    13215≤2^k.val*v-1 → 2^k.val*v-1<50000 → (2^k.val*v-1).Prime →
    2^k.val*v-1=16381 ∨ 2^k.val*v-1=19423 := by
  have table : ∀k : Fin 16, ∀v∈insert 1 free,
      let r := 2^k.val*v-1
      13215≤r → r<50000 → r≠16381 → r≠19423 →
        ∃d∈({2,3,5,7,17,181} : Finset ℕ), 1<d ∧ d<r ∧ d∣r := by decide +kernel
  intro k v vm lo hi pr
  by_contra! off
  obtain ⟨d,_,one,less,dv⟩ := table k v vm lo hi off.1 off.2
  rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

private theorem narrow {r : ℕ} (rp : r.Prime) (lo : 13215≤r) (hi : r<50000)
    (support : ∀c, c.Prime → c≠2 → c∣r+1 → c∈free) : r=16381 ∨ r=19423 := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1≠0)
  have vd : v∣r+1 := ⟨2^k,eq.trans (Nat.mul_comm _ _)⟩
  have pos : 0<v := by
    by_contra! bad
    have zero : v=0 := by omega
    simp [zero] at odd
  have ko : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    have o := Nat.odd_iff.mp odd
    have rr := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    omega
  have twok : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have two_v : 2*v ≤ r+1 := eq ▸ Nat.mul_le_mul_right v twok
  have vk : 2^k ≤ r+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨v,eq⟩
  have kr : k<16 := by
    by_contra! large
    have step : (2:ℕ)^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) large
    norm_num at step
    omega
  have free_factor (p : ℕ) (pp : p.Prime) (pd : p∣v) : p∈free := by
    have off : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
    exact support p pp off (pd.trans vd)
  have floor (p : ℕ) (m : p∈free) : 223≤p :=
    (by decide +kernel : ∀p∈free,223≤p) p m
  have values : v∈insert 1 free := by
    by_cases one : v=1
    · simp [one]
    obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd one
    have pm := free_factor p pp div
    obtain ⟨z,zv⟩ := div
    by_cases z1 : z=1
    · have v_eq : v=p := by simpa [z1] using zv
      rw [v_eq]; exact Finset.mem_insert_of_mem pm
    obtain ⟨q,qp,qz⟩ := Nat.exists_prime_and_dvd z1
    have zd : z∣v := ⟨p,zv.trans (Nat.mul_comm _ _)⟩
    have qm := free_factor q qp (qz.trans zd)
    have zdpos : 0<z := by
      by_contra! bad
      have zero : z=0 := by omega
      rw [zero,mul_zero] at zv
      omega
    have bound := Nat.mul_le_mul (floor p pm) ((floor q qm).trans (Nat.le_of_dvd zdpos qz))
    omega
  have rew : 2^k*v-1=r := by omega
  have candidates := possibilities ⟨k,kr⟩ v values
  specialize candidates (by simpa only [rew] using lo) (by simpa only [rew] using hi)
    (by simpa only [rew] using rp)
  simpa only [rew] using candidates

private theorem narrow_simple {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (rd : r∣n) (er : n.factorization r=1) (low : 13215≤r) (hi : r<50000)
    (previous : ∀c, c.Prime → c≠2 → c∣n → c∣r+1 → c∈Mass.fixed ∨ c=16381 ∨ c=19423) :
    r=16381 ∨ r=19423 := by
  apply narrow rp low hi
  intro c cp c2 cd
  have cc : c∣1+r^n.factorization r := by simpa [er,Nat.add_comm] using cd
  have cn := component hn rp rd cp c2 cc
  have known : c∈Mass.fixed ∨ c=16381 ∨ c=19423 := previous c cp c2 cn cd
  have cs : c∉saturated := by
    intro sat
    have donors : ∀x∈saturated, ∃s∈Mass.fixed,s≠2 ∧ s<13215 ∧ x∣s+1 := by decide +kernel
    obtain ⟨s,ms,s2,sl,d⟩ := donors c sat
    have sp : s.Prime := by
      simp only [Mass.fixed,Finset.mem_insert,Finset.mem_singleton] at ms
      rcases ms with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have es := Mass.small_simple hn hS hmin sp s2 (hf s ms) (by omega)
    have ds : c∣1+s^n.factorization s := by simpa [es,Nat.add_comm] using d
    have sq := collision hn rp rd sp (hf s ms) (by omega) cp c2 cc ds
    have bottom := hmin c ((hS c).mpr ⟨cp,c2,sq⟩)
    have bound := (by decide +kernel : ∀x∈saturated,x≤31) c sat
    omega
  rcases known with m|rfl|rfl
  · exact (by decide +kernel : ∀x∈Mass.fixed,x∉saturated → x∈free) c m cs
  · decide
  · decide

/-- Every odd prime divisor below 25000 is either forced in #44122.H3
or one of the two possible additional simple primes. -/
theorem below_25000 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (r2 : r≠2) (rd : r∣n) (hi : r<25000) :
    r∈Mass.fixed ∨ r=16381 ∨ r=19423 := by
  by_cases fm : r∈Mass.fixed
  · exact Or.inl fm
  have low := Mass.prime_gap hn hS hmin hf rp r2 rd fm
  refine Or.inr (narrow_simple hn hS hmin hf rp rd (Mass.small_simple hn hS hmin rp r2 rd hi)
    low (by omega) ?_)
  intro c cp c2 cn cd
  have half := half_bound rp r2 cp c2 cd
  refine Or.inl ?_
  by_contra missing
  have gap := Mass.prime_gap hn hS hmin hf cp c2 cn missing
  omega

/-- The same list exhausts all *simple* odd prime divisors below 50000. -/
theorem simple_below_50000 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (r2 : r≠2) (rd : r∣n) (er : n.factorization r=1) (hi : r<50000) :
    r∈Mass.fixed ∨ r=16381 ∨ r=19423 := by
  by_cases fm : r∈Mass.fixed
  · exact Or.inl fm
  refine Or.inr (narrow_simple hn hS hmin hf rp rd er (Mass.prime_gap hn hS hmin hf rp r2 rd fm) hi ?_)
  intro c cp c2 cn cd
  have half := half_bound rp r2 cp c2 cd
  have ne25 : c≠25000 := by rintro rfl; exact (by norm_num : ¬(25000:ℕ).Prime) cp
  exact below_25000 hn hS hmin hf cp c2 cn (by omega)

/-- There is at most one further simple prime below 50000. -/
theorem at_most_one_simple_below_50000 {n : ℕ} {S X : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (dis : Disjoint Mass.fixed X)
    (hx : ∀p∈X,p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p<50000) : X.card≤1 := by
  apply Mass.at_most_one hn hS hmin hf dis
  intro p pm
  obtain ⟨pr,ne,dv,ex,lt⟩ := hx p pm
  refine ⟨pr,ne,dv,?_⟩
  rcases simple_below_50000 hn hS hmin hf pr ne dv ex lt with fixed|e|e
  · exact (Finset.disjoint_left.mp dis fixed pm).elim
  · omega
  · omega


end OMA.Large128.LowSupport
end

noncomputable section
/- # Contribution from the repeated odd primes and the remaining ordinary primes -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

noncomputable def component (n p : ℕ) : ℚ :=
  (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p

noncomputable def extras (n : ℕ) (S : Finset ℕ) : Finset ℕ := (n.primeFactors.erase 2 \ S) \ fixed

theorem product_interpolation {X : Finset ℕ} (g : ℕ → ℚ) {t : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hg : ∀ p ∈ X, 0 ≤ g p) :
    ∏ p ∈ X, (1 + t * g p) ≤ 1 + t * ((∏ p ∈ X, (1 + g p)) - 1) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have hgp := hg p (Finset.mem_insert_self _ _)
    have hrest (r : ℕ) (hr : r ∈ X) := hg r (Finset.mem_insert_of_mem hr)
    have hP : 1 ≤ ∏ r ∈ X, (1 + g r) := Finset.one_le_prod
      (fun r hr => by linarith [hrest r hr])
    have cross := mul_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hgp)
      (sub_nonneg.mpr hP)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 + t * g p) * (1 + t * ((∏ r ∈ X, (1 + g r)) - 1)) :=
        mul_le_mul_of_nonneg_left (ih hrest) (by positivity)
      _ ≤ _ := by nlinarith only [cross]

theorem component_eq {n p : ℕ} (hp : 0 < p) :
    component n p = 1 + 1 / (p : ℚ) ^ n.factorization p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  unfold component
  field_simp
  ring

theorem repeated_upper {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hy : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000) :
    ∏ p ∈ S, component n p ≤ 1 + 1 / 625000000 := by
  have hg (p : ℕ) (_ : p ∈ S) : 0 ≤ 5 / (p : ℚ) := by positivity
  have loc (p : ℕ) (hp : p ∈ S) :
      component n p ≤ 1 + (1 / 125000 : ℚ) * (5 / p) := by
    obtain ⟨pr, _, dvd⟩ := (hS p).1 hp
    have he := (pr.pow_dvd_iff_le_factorization hn.2.ne').1 dvd
    have hq : (25000 : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpos : (0 : ℚ) < p := by linarith
    have pw : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
      pow_le_pow_right₀ (by linarith) he
    rw [component_eq pr.pos]
    calc
      _ ≤ 1 + 1 / (p : ℚ) ^ 2 := by gcongr
      _ ≤ _ := by field_simp; nlinarith
  have first := Finset.prod_le_prod (fun p (_ : p ∈ S) => by unfold component; positivity) loc
  have second := product_interpolation (X := S) (fun p => 5 / (p : ℚ))
    (t := 1 / 125000) (by norm_num) (by norm_num) hg
  exact le_trans first (le_trans second (by linarith))

theorem extras_balance {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (h2 : 2 ∣ n) :
    component n 2 * (∏ p ∈ S, component n p) *
        (8796093022208 / 4398379319617) * (∏ p ∈ extras n S, weight p) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have total : ∏ p ∈ n.primeFactors, component n p = 2 := by
    unfold component
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hn0)
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have subS : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨pr, ne, dvd⟩ := (hS p).1 hp
    exact Finset.mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr ⟨pr,
      dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) dvd, hn0⟩⟩
  have cert : ∀ p ∈ fixed, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have subF : fixed ⊆ n.primeFactors.erase 2 \ S := by
    intro p hp
    obtain ⟨pr, ne, lt⟩ := cert p hp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,
      Nat.mem_primeFactors.mpr ⟨pr, hfixed p hp, hn0⟩⟩, fun m => (not_le_of_gt lt) (hmin p m)⟩
  have one (p : ℕ) (hp : p ∈ n.primeFactors.erase 2 \ S) : component n p = weight p := by
    obtain ⟨he, hs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ne, hnmem⟩ := Finset.mem_erase.mp he
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hnmem
    have pos := pr.factorization_pos_of_dvd hn0 dvd
    have e : n.factorization p = 1 := by
      by_contra h
      exact hs ((hS p).2 ⟨pr, ne, (pr.pow_dvd_iff_le_factorization hn0).2 (by omega)⟩)
    simp [component, weight, e]
  have eval : ∏ p ∈ fixed, weight p = 8796093022208 / 4398379319617 := by decide +kernel
  have hF : ∏ p ∈ fixed, component n p = 8796093022208 / 4398379319617 :=
    (Finset.prod_congr rfl (fun p hp => one p (subF hp))).trans eval
  have hX : ∏ p ∈ extras n S, component n p = ∏ p ∈ extras n S, weight p :=
    Finset.prod_congr rfl (fun p hp => one p (Finset.mem_sdiff.mp hp).1)
  rw [← Finset.mul_prod_erase _ _ htwo, ← Finset.prod_sdiff subS, ← Finset.prod_sdiff subF, hF] at total
  change (∏ p ∈ (n.primeFactors.erase 2 \ S) \ fixed, component n p) = _ at hX
  rw [hX] at total
  linarith only [total]

theorem lower_extras {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (h128 : 128 ≤ padicValNat 2 n) (hy : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000) :
    1000075670 / 1000000000 ≤ ∏ p ∈ extras n S, weight p := by
  have h2 := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 128) h128)
  have hb := extras_balance hn hS hmin hfixed h2
  have two : component n 2 ≤ 1 + 1 / (2 : ℚ) ^ 128 := by
    have he : 128 ≤ n.factorization 2 := (n.factorization_def Nat.prime_two).symm ▸ h128
    have pw : (2 : ℚ)^128 ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) he
    rw [component_eq (by decide : 0 < 2)]
    push_cast
    gcongr
  have sr := repeated_upper hn hS hmin hy
  have x0 : 0 ≤ ∏ p ∈ extras n S, weight p := Finset.prod_nonneg (by
    intro p hp
    unfold weight
    positivity)
  have s0 : 0 ≤ ∏ p ∈ S, component n p := Finset.prod_nonneg (by
    intro p hp
    unfold component
    positivity)
  have hs := mul_le_mul two sr s0 (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by norm_num : (0 : ℚ) ≤ 8796093022208 / 4398379319617)) x0
  rw [hb] at hm
  norm_num at hm ⊢
  linarith

end OMA.Large128.Mass
end

noncomputable section
/- # Minimum number of ordinary primes after the nine prescribed primes are removed -/

open scoped BigOperators
open Erdos1052

namespace OMA.Large128.Mass

private theorem no_prime_interval {r : ℕ} (pr : r.Prime) :
    ¬(68378 ≤ r ∧ r ≤ 68386) ∧ ¬(41348 ≤ r ∧ r ≤ 41350) := by
  constructor <;> rintro ⟨lo,hi⟩ <;> interval_cases r <;> norm_num at pr

theorem four_if_large {X : Finset ℕ}
    (large : ∀ p ∈ X, 50000 ≤ p)
    (lower : 1000075670 / 1000000000 ≤ ∏ p ∈ X, weight p) :
    4 ≤ X.card := by
  by_contra! few
  have up (p : ℕ) (hp : p ∈ X) : weight p ≤ (50001 / 50000 : ℚ) := by
    have h : (50000 : ℚ) ≤ p := by exact_mod_cast large p hp
    unfold weight
    field_simp
    linarith
  have b := Finset.prod_le_prod (fun p (_ : p ∈ X) => by unfold weight; positivity) up
  rw [Finset.prod_const] at b
  have c : (50001/50000 : ℚ)^X.card ≤ (50001/50000 : ℚ)^3 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [le_trans (le_trans lower b) c]

theorem three_if_small {X : Finset ℕ} {p : ℕ} (pm : p ∈ X)
    (choice : p = 16381 ∨ p = 19423) (pr : ∀r∈X, r.Prime)
    (lower : 1000075670 / 1000000000 ≤ ∏ r ∈ X, weight r)
    (upper : ∏ r ∈ X, weight r ≤ 4398379319617 / 4398046511104) : 3 ≤ X.card := by
  by_contra! few
  have erase := Finset.card_erase_of_mem pm
  rw [← Finset.mul_prod_erase _ _ pm] at lower upper
  by_cases empty : X.erase p = ∅
  · rw [empty,Finset.prod_empty,mul_one] at lower
    rcases choice with rfl | rfl <;> norm_num [weight] at lower
  · have pos : 0 < (X.erase p).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show (X.erase p).card = 1 by omega)
    have rmem : r ∈ X.erase p := hr ▸ Finset.mem_singleton_self r
    have rp := pr r (Finset.mem_erase.mp rmem).2
    have hp : (0 : ℚ) < r := by exact_mod_cast rp.pos
    rw [hr,Finset.prod_singleton] at lower upper
    have bounds := no_prime_interval rp
    rcases choice with rfl | rfl
    · norm_num [weight] at lower upper
      field_simp at lower upper
      have a : 68378 ≤ r := by
        by_contra! h
        have hh : (r : ℚ) ≤ 68377 := by exact_mod_cast (show r ≤ 68377 by omega)
        linarith
      have b : r ≤ 68386 := by
        by_contra! h
        have hh : (68387 : ℚ) ≤ r := by exact_mod_cast (show 68387 ≤ r by omega)
        linarith
      exact bounds.1 ⟨a,b⟩
    · norm_num [weight] at lower upper
      field_simp at lower upper
      have a : 41348 ≤ r := by
        by_contra! h
        have hh : (r : ℚ) ≤ 41347 := by exact_mod_cast (show r ≤ 41347 by omega)
        linarith
      have b : r ≤ 41350 := by
        by_contra! h
        have hh : (41351 : ℚ) ≤ r := by exact_mod_cast (show 41351 ≤ r by omega)
        linarith
      exact bounds.2 ⟨a,b⟩

theorem extras_card {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hmin : ∀q∈S, 25000≤q) (fd : ∀p∈fixed, p∣n)
    (ha : 128 ≤ padicValNat 2 n) (hy : ∏p∈S,(1+5/(p:ℚ)) ≤ 5001/5000) :
    3 ≤ (extras n S).card ∧
    ((¬16381∣n ∧ ¬19423∣n) → 4 ≤ (extras n S).card) := by
  let X := extras n S
  have simple (p : ℕ) (m : p ∈ X) : p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p∉fixed := by
    obtain ⟨m, nf⟩ := Finset.mem_sdiff.mp m
    obtain ⟨m, ns⟩ := Finset.mem_sdiff.mp m
    obtain ⟨ne, m⟩ := Finset.mem_erase.mp m
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp m
    have hp := pr.factorization_pos_of_dvd hn.2.ne' dv
    refine ⟨pr,ne,dv,?_,nf⟩
    by_contra bad
    exact ns ((hS p).2 ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)
  have lo := lower_extras hn hS hmin fd ha hy
  have dis : Disjoint fixed X := Finset.disjoint_left.mpr
    (fun p pf xp => (Finset.mem_sdiff.mp xp).2 pf)
  have up := extra_product hn hS hmin fd dis (fun p m => by
    obtain ⟨pr, _, dv, e, _⟩ := simple p m
    exact ⟨pr,dv,e⟩)
  have options (p : ℕ) (m : p ∈ X) (small : p < 50000) : p=16381 ∨ p=19423 := by
    obtain ⟨pr, ne, dv, e, nf⟩ := simple p m
    exact (OMA.Large128.LowSupport.simple_below_50000 hn hS hmin fd pr ne dv e small).resolve_left nf
  have large_case (none : ∀p∈X, p≠16381 ∧ p≠19423) : 4 ≤ X.card := by
    apply four_if_large _ lo
    intro p m
    by_contra! h
    rcases options p m h with h1 | h2
    · exact (none p m).1 h1
    · exact (none p m).2 h2
  constructor
  · by_cases small : ∃p∈X, p<50000
    · obtain ⟨p,m,h⟩ := small
      exact three_if_small m (options p m h) (fun q mq => (simple q mq).1) lo up
    · push Not at small
      exact le_trans (by decide : 3 ≤ 4) (four_if_large small lo)
  · rintro ⟨n1,n2⟩
    apply large_case
    intro p m
    have d := (simple p m).2.2.1
    exact ⟨fun e => n1 (e ▸ d),fun e => n2 (e ▸ d)⟩

end OMA.Large128.Mass
end

noncomputable section
/- The exact residual mass for the 19423 branch, and the rational bounds for two primes. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

abbrev L : ℚ := 1942446973841/1942400000000
abbrev U : ℚ := 140740892133313/140737488355328

private theorem wmono {x y : ℕ} (xp : 0 < x) (le : x ≤ y) : weight y ≤ weight x := by
  have xq : (0:ℚ) < x := by exact_mod_cast xp
  have lq : (x:ℚ) ≤ y := by exact_mod_cast le
  exact (div_le_div_iff₀ (xq.trans_le lq) xq).mpr (by nlinarith)

private theorem wprod {a b x y : ℕ} (ap : 0 < a) (bp : 0 < b) (ax : a ≤ x) (bv : b ≤ y) :
    weight x * weight y ≤ weight a * weight b :=
  mul_le_mul (wmono ap ax) (wmono bp bv) (by unfold weight; positivity) (by unfold weight; positivity)

theorem pair_bounds {q r : ℕ} (base : 50000 ≤ q) (order : q < r) (lower : L ≤ weight q*weight r) :
    q ≤ 82702 ∧ r ≤ 239044 := by
  constructor
  · by_contra! large
    have bounds := wprod (by decide : 0 < 82703) (by decide : 0 < 82703) (by omega : 82703 ≤ q) (by omega : 82703 ≤ r)
    exact (not_lt_of_ge (lower.trans bounds)) (by norm_num [weight,L])
  · by_contra! large
    have bounds := wprod (by decide : 0 < 50000) (by decide : 0 < 239045) base (by omega : 239045 ≤ r)
    exact (not_lt_of_ge (lower.trans bounds)) (by norm_num [weight,L])

private theorem weight_from_kernel {q u : ℕ} (large : 50000 ≤ q) (upos : 0 < u) (half : 2*u ≤ q+1) :
    weight q ≤ 1+(5/(u:ℚ))/9 := by
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have upos' : (0:ℚ)<u := by exact_mod_cast upos
  have small : 9*(u:ℚ) ≤ 5*q := by exact_mod_cast (show 9*u ≤ 5*q by omega)
  unfold weight
  field_simp
  nlinarith

theorem no_distinct_kernels {q r u v : ℕ} (ql : 50000 ≤ q) (rl : 50000 ≤ r)
    (up : 0 < u) (vp : 0 < v) (halfq : 2*u ≤ q+1) (halfr : 2*v ≤ r+1)
    (lower : L ≤ weight q * weight r)
    (thin : (1+5/(u:ℚ))*(1+5/(v:ℚ)) ≤ 5001/5000) : False := by
  have left := weight_from_kernel ql up halfq
  have right := weight_from_kernel rl vp halfr
  have pair := mul_le_mul left right (by unfold weight; positivity : 0 ≤ weight r) (by positivity)
  let A : ℚ := 5/u
  let B : ℚ := 5/v
  change (1+A)*(1+B) ≤ 5001/5000 at thin
  change weight q*weight r ≤ (1+A/9)*(1+B/9) at pair
  have cross : 0 ≤ A*B := by dsimp [A,B]; positivity
  have interp : (1+A/9)*(1+B/9) ≤ 1+((1+A)*(1+B)-1)/9 := by nlinarith only [cross]
  have lim := lower.trans (pair.trans interp)
  norm_num [L] at lim
  linarith

theorem near2 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (2*q-1 ≤ r ∧ r ≤ 2*q+1)) : False := by
  have qpos := qp.pos
  have bottom : 62022 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 62021) (by omega : r ≤ 124043)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 62026 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 62027) (by decide : 0 < 124053) (by omega : 62027 ≤ q) (by omega : 124053 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem near3 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (3*q-1 ≤ r ∧ r ≤ 3*q+2)) : False := by
  have qpos := qp.pos
  have bottom : 55130 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 55129) (by omega : r ≤ 165389)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 55134 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 55135) (by decide : 0 < 165404) (by omega : 55135 ≤ q) (by omega : 165404 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem near4 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (4*q-1 ≤ r ∧ r ≤ 4*q+3)) : False := by
  have qpos := qp.pos
  have bottom : 51685 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 51684) (by omega : r ≤ 206739)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 51688 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 51689) (by decide : 0 < 206755) (by omega : 51689 ≤ q) (by omega : 206755 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed126943 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=126943) : False := by
  have qpos := qp.pos
  have bottom : 61322 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 61321) (by omega : r ≤ 126943)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 61328 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 61329) (by decide : 0 < 126943) (by omega : 61329 ≤ q) (by omega : 126943 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed131071 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=131071) : False := by
  have qpos := qp.pos
  have bottom : 60403 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 60402) (by omega : r ≤ 131071)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 60409 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 60410) (by decide : 0 < 131071) (by omega : 60410 ≤ q) (by omega : 131071 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed155383 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=155383) : False := by
  have qpos := qp.pos
  have bottom : 56340 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 56339) (by omega : r ≤ 155383)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 56345 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 56346) (by decide : 0 < 155383) (by omega : 56346 ≤ q) (by omega : 155383 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

end OMA.Large128.With19423
end

noncomputable section
/- Ordinary successor factorizations below the pair mass cutoff. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

noncomputable def heads : Finset ℕ := {223,3967,8191,19423}
private noncomputable def odds : Finset ℕ := {1,223,3967,8191,19423,49729}

theorem twice_dvd {r c : ℕ} (rp : r.Prime) (r2 : r≠2) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣r+1) : 2*c∣r+1 := by
  have even : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have cop : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp d).symm)
  exact cop.mul_dvd_of_dvd_of_dvd even dv

private theorem tiny_odd {v : ℕ} (positive : 0 < v) (odd : Odd v) (cap : v ≤ 119522)
    (allowed : ∀p,p.Prime → p∣v → p∈heads) : v∈odds := by
  by_cases one : v=1
  · simp [one,odds]
  obtain ⟨x,xp,xd⟩ := Nat.exists_prime_and_dvd one
  have xm := allowed x xp xd
  obtain ⟨z,eq⟩ := xd
  by_cases z1 : z=1
  · have vx : v=x := by simpa [z1] using eq
    rw [vx]
    exact (by decide : heads⊆odds) xm
  obtain ⟨y,yp,yd⟩ := Nat.exists_prime_and_dvd z1
  have zv : z∣v := ⟨x,eq.trans (mul_comm _ _)⟩
  have ym := allowed y yp (yd.trans zv)
  have zp : 0<z := by
    by_contra! h
    have zero : z=0 := by omega
    rw [zero,mul_zero] at eq
    omega
  have size : x*y ≤ 119522 := by
    have le := Nat.mul_le_mul_left x (Nat.le_of_dvd zp yd)
    omega
  have both := (by decide +kernel : ∀x∈heads,∀y∈heads,x*y≤119522 → x=223 ∧ y=223) x xm y ym size
  rcases both with ⟨rfl,rfl⟩
  obtain ⟨k,zk⟩ := yd
  have ov := Nat.odd_iff.mp odd
  have vk : v=49729 := by omega
  simp [vk,odds]

private theorem pure_table : ∀k : Fin 18, ∀v∈odds,
    let t := 2^k.val*v-1
    50000≤t → t≤239044 → t≠126943 → t≠131071 → t≠155383 →
      ∃d∈({3,5,7,271}: Finset ℕ),
        1 < d ∧ d < t ∧ d∣t := by decide +kernel

theorem pure_options {r : ℕ} (rp : r.Prime) (lo : 50000 ≤ r) (hi : r ≤ 239044)
    (support : ∀c,c.Prime → c≠2 → c∣r+1 → c∈heads) : r=126943 ∨ r=131071 ∨ r=155383 := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1≠0)
  have vp : 0<v := by have := Nat.odd_iff.mp odd; omega
  have kp : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp odd
    have := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    omega
  have two : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have vv := Nat.mul_le_mul_right v two
  have cap : v ≤ 119522 := by omega
  have vd : v∣r+1 := ⟨2^k,eq.trans (mul_comm _ _)⟩
  have kk : k < 18 := by
    by_contra! bad
    have big : (2:ℕ)^18 ≤ 2^k := Nat.pow_le_pow_right (by decide) bad
    have le : 2^k ≤ r+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨v,eq⟩
    norm_num at big
    omega
  have vm := tiny_odd vp odd cap (fun c cp cd => support c cp (fun two => by
    subst c
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr cd)) (cd.trans vd))
  by_contra! none
  have tv : 2^k*v-1=r := by omega
  have table := pure_table ⟨k,kk⟩ v vm
  dsimp only at table
  rw [tv] at table
  obtain ⟨d,_,gt,lt,dv⟩ := table lo hi none.1 none.2.1 none.2.2
  have pair := (Nat.dvd_prime rp).mp dv
  omega

/-- One repeated prime must divide the successor of the smaller member. -/
theorem smaller_from_kernel {q u : ℕ} (ql : 50000 ≤ q) (qh : q ≤ 82702) (ul : 25000 ≤ u)
    (dv : 2*u∣q+1) : q+1=2*u := by
  obtain ⟨j,eq⟩ := dv
  by_cases zero : j=0
  · simp [zero] at eq
  by_cases one : j=1
  · simpa [one] using eq
  have le := Nat.mul_le_mul_left (2*u) (show 2 ≤ j by omega)
  omega

/-- A direct q-edge or a repeated factor shared by q+1,r+1 gives a narrow linear band. -/
theorem no_pair_link {q r : ℕ} (qp : q.Prime) (ql : 50000 ≤ q) (ord : q < r)
    (rh : r ≤ 239044) (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U)
    (link : (2*q ∣ r+1) ∨ (q+1 ∣ r+1)) : False := by
  rcases link with direct|shared
  · obtain ⟨j,eq⟩ := direct
    have max : j ≤ 2 := by
      by_contra! large
      have le := Nat.mul_le_mul_left (2*q) large
      omega
    interval_cases j
    · simp at eq
    · exact near2 qp (by omega) lower upper (by omega)
    · exact near4 qp (by omega) lower upper (by omega)
  · obtain ⟨j,eq⟩ := shared
    have max : j ≤ 4 := by
      by_contra! large
      have le := Nat.mul_le_mul_left (q+1) large
      omega
    interval_cases j
    · simp at eq
    · simp at eq; omega
    · exact near2 qp (by omega) lower upper (by omega)
    · exact near3 qp (by omega) lower upper (by omega)
    · exact near4 qp (by omega) lower upper (by omega)

end OMA.Large128.With19423
end

noncomputable section
/- The successor alternatives exhaust every possible pair in the residual mass interval. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

theorem pair_impossible {q r : ℕ} {S : Finset ℕ} (qprime : q.Prime) (rprime : r.Prime)
    (ql : 50000 ≤ q) (order : q < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U)
    (floor : ∀s∈S,25000 ≤ s) (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000)
    (qs : ∀c,c.Prime → c≠2 → c∣q+1 → c∈heads ∨ c∈S)
    (rs : ∀c,c.Prime → c≠2 → c∣r+1 → c∈heads ∨ c=q ∨ c∈S) : False := by
  obtain ⟨qh,rh⟩ := pair_bounds ql order lower
  have rl : 50000 ≤ r := by omega
  have x : ∃u∈S,u.Prime ∧ u≠2 ∧ u∣q+1 := by
    by_contra none
    have vals := pure_options qprime ql (by omega) (fun c cp c2 dc =>
      (qs c cp c2 dc).resolve_right (fun m => none ⟨c,m,cp,c2,dc⟩))
    omega
  obtain ⟨u,um,up,u2,uq⟩ := x
  have uq2 := twice_dvd qprime (by omega) up u2 uq
  have qeq := smaller_from_kernel ql qh (floor u um) uq2
  by_cases direct : q∣r+1
  · exact no_pair_link qprime ql order rh lower upper (Or.inl (twice_dvd rprime (by omega) qprime (by omega) direct))
  by_cases kernel : ∃v∈S,v.Prime ∧ v≠2 ∧ v∣r+1
  · obtain ⟨v,vm,vp,v2,vr⟩ := kernel
    have vr2 := twice_dvd rprime (by omega) vp v2 vr
    by_cases same : u=v
    · subst v
      exact no_pair_link qprime ql order rh lower upper (Or.inr (qeq.symm ▸ vr2))
    have sub : ({u,v}:Finset ℕ)⊆S := by
      intro t mt
      rcases Finset.mem_insert.mp mt with rfl|h
      · exact um
      · rw [Finset.mem_singleton] at h
        subst t
        exact vm
    have cap := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x:ℕ => 1+5/(x:ℚ)) sub
      (fun _ _ => by positivity) (fun z _ _ => by
        have non : (0:ℚ) ≤ 5/(z:ℚ) := by positivity
        linarith)
    rw [Finset.prod_pair same] at cap
    exact no_distinct_kernels ql rl up.pos vp.pos (Nat.le_of_dvd (Nat.succ_pos _) uq2)
      (Nat.le_of_dvd (Nat.succ_pos _) vr2) lower (cap.trans thin)
  · have vals := pure_options rprime rl rh (fun c cp c2 dc =>
      (rs c cp c2 dc).resolve_right (fun h => h.elim (fun eq => direct (eq ▸ dc))
        (fun m => kernel ⟨c,m,cp,c2,dc⟩)))
    rcases vals with eq|eq|eq
    · exact fixed126943 qprime rprime.pos lower upper eq
    · exact fixed131071 qprime rprime.pos lower upper eq
    · exact fixed155383 qprime rprime.pos lower upper eq

end OMA.Large128.With19423
end

noncomputable section
/- With 19423 present, the residual product needs at least three additional simple primes. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052 OMA.ElevenIndexPairs

private noncomputable def known : Finset ℕ := insert 19423 fixed
private noncomputable def spent : Finset ℕ := {3,5,7,19,31,607}

theorem extras_data {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (mem : p∈extras n S) :
    p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p∉fixed := by
  obtain ⟨m,nf⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨m,ns⟩ := Finset.mem_sdiff.mp m
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp m
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dv
  refine ⟨pr,ne,dv,?_,nf⟩
  by_contra bad
  exact ns ((hS p).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem known_numbers : ∀s∈known,s.Prime ∧ s≠2 ∧ s<25000 := by
  intro s m
  simp only [known,fixed,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem known_donor : ∀c∈spent,∃s∈known,c∣s+1 := by decide +kernel
private theorem open_choice : ∀c∈known,c∉spent → c∈heads := by decide +kernel

theorem free_successor {n z c : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n)
    (zm : z∈extras n S) (zl : 50000 ≤ z) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣z+1) : c∈heads ∨ c∈S ∨ (c∈(extras n S).erase 19423 ∧ c < z) := by
  by_cases inKernel : c∈S
  · exact Or.inr (Or.inl inKernel)
  obtain ⟨zp,_,zn,ze,_⟩ := extras_data hn hS zm
  have comp : c∣1+z^n.factorization z := by simpa [ze,Nat.add_comm] using dv
  have cn := OMA.ElevenIndexPairs.component hn zp zn cp c2 comp
  by_cases ck : c∈known
  · refine Or.inl (open_choice c ck ?_)
    intro used
    obtain ⟨s,sm,ds⟩ := known_donor c used
    obtain ⟨sp,s2,sl⟩ := known_numbers s sm
    have sn : s∣n := by
      rcases Finset.mem_insert.mp sm with eq|sf
      · exact eq ▸ d194
      · exact fd s sf
    have se := small_simple hn hS floor sp s2 sn sl
    have sq := collision hn zp zn sp sn (by omega) cp c2 comp
      (by simpa [se,Nat.add_comm] using ds)
    exact inKernel ((hS c).2 ⟨cp,c2,sq⟩)
  have nf : c∉fixed := fun cf => ck (Finset.mem_insert_of_mem cf)
  have cm : c∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨c2,Nat.mem_primeFactors.mpr ⟨cp,cn,hn.2.ne'⟩⟩,inKernel⟩,nf⟩
  have not194 : c≠19423 := fun eq => ck (by simp [known,eq])
  have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd zp (by omega) cp c2 dv)
  exact Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨not194,cm⟩,by omega⟩)

private theorem support {n q r z c : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (all : extras n S = {19423,q,r})
    (zm : z∈extras n S) (zl : 50000 ≤ z) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣z+1) : c∈heads ∨ c=q ∨ c=r ∨ c∈S := by
  rcases free_successor hn hS floor fd d194 zm zl cp c2 dv with h|h|⟨ce,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨ne,cm⟩ := Finset.mem_erase.mp ce
    rw [all] at cm
    simp only [Finset.mem_insert,Finset.mem_singleton] at cm
    exact Or.inr ((cm.resolve_left ne).imp_right Or.inl)

theorem four_with_19423 {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000)
    (d194 : 19423∣n) (off163 : ¬16381∣n) : 4 ≤ (extras n S).card := by
  classical
  let X := extras n S
  have min := (extras_card hn hS floor fd ha thin).1
  by_contra! few
  change 3 ≤ X.card at min
  change X.card < 4 at few
  have Xcard : X.card=3 := by omega
  have pp : Nat.Prime 19423 := by norm_num1
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈X := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨pp,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  have cy : (X.erase 19423).card=2 := by rw [Finset.card_erase_of_mem pm,Xcard]
  have sorted : ∃q r, q<r ∧ X.erase 19423={q,r} := by
    obtain ⟨x,y,ne,h⟩ := Finset.card_eq_two.mp cy
    rcases lt_or_gt_of_ne ne with ord|ord
    · exact ⟨x,y,ord,h⟩
    · exact ⟨y,x,ord,h.trans (Finset.pair_comm _ _)⟩
  obtain ⟨q,r,order,pair⟩ := sorted
  have qer : q∈X.erase 19423 := by rw [pair]; simp
  have rer : r∈X.erase 19423 := by rw [pair]; simp
  have qm := (Finset.mem_erase.mp qer).2
  have rm := (Finset.mem_erase.mp rer).2
  have qdata := extras_data hn hS qm
  have rdata := extras_data hn hS rm
  have ql : 50000 ≤ q := by
    by_contra! small
    rcases OMA.Large128.LowSupport.simple_below_50000 hn hS floor fd qdata.1 qdata.2.1
      qdata.2.2.1 qdata.2.2.2.1 small with fm|eq|eq
    · exact qdata.2.2.2.2 fm
    · exact off163 (eq ▸ qdata.2.2.1)
    · exact (Finset.mem_erase.mp qer).1 eq
  have actual : extras n S={19423,q,r} := by
    change X=insert 19423 {q,r}
    rw [←pair,Finset.insert_erase pm]
  have lo := lower_extras hn hS floor fd ha thin
  have dis : Disjoint fixed X := Finset.disjoint_left.mpr (fun s sf sx => (Finset.mem_sdiff.mp sx).2 sf)
  have hi := extra_product hn hS floor fd dis (fun z h => by
    obtain ⟨zp,_,zn,ze,_⟩ := extras_data hn hS h
    exact ⟨zp,zn,ze⟩)
  change 1000075670/1000000000 ≤ ∏u∈X,weight u at lo
  rw [←Finset.mul_prod_erase _ _ pm,pair,Finset.prod_pair (Nat.ne_of_lt order)] at lo hi
  have val : weight 19423=19424/19423 := by norm_num [weight]
  rw [val] at lo hi
  apply pair_impossible qdata.1 rdata.1 ql order (by dsimp [L]; linarith) (by dsimp [U]; linarith) floor thin
  · intro c cp c2 div
    have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd qdata.1 qdata.2.1 cp c2 div)
    rcases support hn hS floor fd d194 actual qm ql cp c2 div with h|h|h|h
    · exact Or.inl h
    · omega
    · omega
    · exact Or.inr h
  · intro c cp c2 div
    have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd rdata.1 rdata.2.1 cp c2 div)
    rcases support hn hS floor fd d194 actual rm (by omega) cp c2 div with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
    · exact Or.inr (Or.inr h)

end OMA.Large128.With19423
end

noncomputable section
/- Specific deficit when every remaining simple successor has a different repeated prime divisor. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

private abbrev scale : ℚ := 50001/500000

private theorem one_kernel {p u : ℕ} (pl : 50000 ≤ p) (positive : 0 < u) (half : 2*u ≤ p+1) :
    weight p ≤ 1+scale*(5/(u:ℚ)) := by
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have up : (0:ℚ)<u := by exact_mod_cast positive
  have linear : 100000*(u:ℚ) ≤ 50001*p := by exact_mod_cast (show 100000*u ≤ 50001*p by omega)
  unfold weight scale
  field_simp
  nlinarith

/-- The product of all simple factors that can be assigned different repeated
successor factors is at most 1.0000200004. -/
theorem injective_kernel_cap {T S : Finset ℕ} (f : ℕ → ℕ)
    (large : ∀p∈T,50000 ≤ p) (assign : ∀p∈T,f p∈S ∧ 0 < f p ∧ 2*f p ≤ p+1)
    (inj : Set.InjOn f (T: Set ℕ)) (thin : ∏u∈S,(1+5/(u:ℚ)) ≤ 5001/5000) :
    ∏p∈T,weight p ≤ 2500050001/2500000000 := by
  let V := T.image f
  let g : ℕ → ℚ := fun u => 1+scale*(5/(u:ℚ))
  have first : ∏p∈T,weight p ≤ ∏p∈T,g (f p) := by
    apply Finset.prod_le_prod (fun p _ => by unfold weight; positivity)
    intro p pm
    exact one_kernel (large p pm) (assign p pm).2.1 (assign p pm).2.2
  have image : ∏u∈V,g u = ∏p∈T,g (f p) := Finset.prod_image (fun x hx y hy eq => inj hx hy eq)
  have subset : V ⊆ S := by
    intro u um
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp um
    exact (assign p pm).1
  have bounds (u : ℕ) : 1 ≤ g u := by
    dsimp [g,scale]
    have pos : 0 ≤ (5:ℚ)/u := by positivity
    linarith
  have second := Finset.prod_le_prod_of_subset_of_one_le (f:=g) subset
    (fun p _ => (by norm_num : (0:ℚ)≤1).trans (bounds p)) (fun p _ _ => bounds p)
  have weighted := product_interpolation (X:=S) (fun i => 5/(i:ℚ)) (t:=scale)
    (by norm_num [scale]) (by norm_num [scale]) (fun i _ => by positivity)
  change ∏u∈S,g u ≤ _ at weighted
  rw [←image] at first
  have result := first.trans (second.trans weighted)
  dsimp only [scale] at result
  linarith

/-- The complete residual set must either have an ordinary-only successor or
two distinct successors sharing a repeated prime. -/
theorem kernel_dilemma {T S : Finset ℕ} (large : ∀p∈T,50000 ≤ p)
    (simple : ∀p∈T,p.Prime) (repeatPrime : ∀u∈S,u.Prime ∧ u≠2)
    (lower : L ≤ ∏p∈T,weight p) (thin : ∏u∈S,(1+5/(u:ℚ)) ≤ 5001/5000) :
    (∃p∈T,∀u∈S,¬u∣p+1) ∨
      (∃p∈T,∃q∈T,p≠q ∧ ∃u∈S,u∣p+1 ∧ u∣q+1) := by
  classical
  by_cases uncovered : ∃p∈T,∀u∈S,¬u∣p+1
  · exact Or.inl uncovered
  right
  by_contra shared
  have cover (p : ℕ) (pm : p∈T) : ∃u∈S,u∣p+1 := by
    by_contra none
    exact uncovered ⟨p,pm,fun u um du => none ⟨u,um,du⟩⟩
  let f : ℕ → ℕ := fun p => if h : p∈T then (cover p h).choose else 0
  have use' (p : ℕ) (pm : p∈T) : f p∈S ∧ f p∣p+1 := by
    simpa only [f,dif_pos pm] using (cover p pm).choose_spec
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro p pm q qm eq
    by_contra ne
    exact shared ⟨p,pm,q,qm,ne,f p,(use' p pm).1,(use' p pm).2,eq.symm ▸ (use' q qm).2⟩
  have cap := injective_kernel_cap f large (fun p pm => by
    obtain ⟨um,dp⟩ := use' p pm
    obtain ⟨up,u2⟩ := repeatPrime _ um
    have base := large p pm
    exact ⟨um,up.pos,Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd (simple p pm) (by omega) up u2 dp)⟩) inj thin
  exact (not_lt_of_ge (lower.trans cap)) (by norm_num [L])

end OMA.Large128.With19423
end

noncomputable section
/- Successor factors of the actual remaining simple primes, including the smallest. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

theorem remaining_bounds {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    (∀p∈(extras n S).erase 19423,p.Prime ∧ 50000 ≤ p) ∧
      L ≤ ∏p∈(extras n S).erase 19423,weight p := by
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  constructor
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,p2,pn,pe,nf⟩ := extras_data hn hS mem
    refine ⟨pp,?_⟩
    by_contra! small
    rcases OMA.Large128.LowSupport.simple_below_50000 hn hS floor fd pp p2 pn pe small with mf|eq|eq
    · exact nf mf
    · exact off163 (eq ▸ pn)
    · exact ne eq
  · have lo := lower_extras hn hS floor fd ha thin
    rw [←Finset.mul_prod_erase _ _ pm,show weight 19423=19424/19423 by norm_num [weight]] at lo
    dsimp [L]
    linarith

theorem raw_kernel_dilemma {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    let T := (extras n S).erase 19423
    (∃p∈T,∀u∈S,¬u∣p+1) ∨ (∃p∈T,∃q∈T,p≠q ∧ ∃u∈S,u∣p+1 ∧ u∣q+1) := by
  obtain ⟨data,low⟩ := remaining_bounds hn hS floor fd ha thin d194 off163
  exact kernel_dilemma (fun r hr => (data r hr).2) (fun r hr => (data r hr).1)
    (fun s m => ⟨((hS s).1 m).1,((hS s).1 m).2.1⟩) low thin

/-- Up to 239044 the least remaining simple prime has only three ordinary
possibilities, or its successor is twice, four times or eight times a repeated prime. -/
theorem raw_least_options {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (pm : p∈(extras n S).erase 19423)
    (least : ∀q∈(extras n S).erase 19423,p ≤ q) (low : 50000 ≤ p) (high : p ≤ 239044) :
    (p=126943 ∨ p=131071 ∨ p=155383) ∨ ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u := by
  have mem := (Finset.mem_erase.mp pm).2
  have pp := (extras_data hn hS mem).1
  have resolved (c : ℕ) (cp : c.Prime) (c2 : c≠2) (dv : c∣p+1) : c∈heads ∨ c∈S := by
    rcases free_successor hn hS floor fd d194 mem low cp c2 dv with h|h|⟨m,h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim ((Nat.not_lt_of_ge (least c m)) h)
  by_cases someKernel : ∃u∈S,u∣p+1
  · right
    obtain ⟨u,um,dv⟩ := someKernel
    obtain ⟨up,u2,_⟩ := (hS u).mp um
    have base := floor _ um
    obtain ⟨k,eq⟩ := twice_dvd pp (by omega) up u2 dv
    have max : k ≤ 4 := by
      by_contra! highk
      have upper := Nat.mul_le_mul_left (2*u) highk
      omega
    refine ⟨u,um,?_⟩
    interval_cases k
    · simp at eq
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · have tri := resolved 3 Nat.prime_three (by decide) ⟨2*u,by omega⟩
      rcases tri with small|kernel
      · exact False.elim ((by decide : 3∉heads) small)
      · have := floor _ kernel
        omega
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inl (pure_options pp low high (fun c cp c2 dc => (resolved c cp c2 dc).resolve_right
      (fun m => someKernel ⟨c,m,dc⟩)))

theorem raw_least_under_100000 {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (pm : p∈(extras n S).erase 19423)
    (least : ∀q∈(extras n S).erase 19423,p ≤ q) (low : 50000 ≤ p) (high : p < 100000) :
    (p+1)/2∈S := by
  rcases raw_least_options hn hS floor fd d194 pm least low (by omega) with pure|⟨u,um,shape⟩
  · omega
  · have bound := floor _ um
    have up := ((hS u).mp um).1
    have ne : u≠25000 := fun eq => (by norm_num1 : ¬Nat.Prime 25000) (eq ▸ up)
    have same : (p+1)/2=u := by omega
    exact same ▸ um

end OMA.Large128.With19423
end

noncomputable section
/- With the minimum possible four extra primes, a concrete small repeated prime is forced. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

theorem raw_four_small_kernel {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n)
    (card : (extras n S).card=4) :
    let T := (extras n S).erase 19423
    ∃p∈T,(∀q∈T,p≤q) ∧ p ≤ 124021 ∧ ∃u∈S,u ≤ 62011 ∧ (p+1=2*u ∨ p+1=4*u) := by
  classical
  let T := (extras n S).erase 19423
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  have count : T.card=3 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem pm,card]
  have nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' nonempty
  have mem : p∈T := T.min'_mem nonempty
  have least : ∀q∈T,p≤q := fun q qm => T.min'_le q qm
  obtain ⟨data,low⟩ := remaining_bounds hn hS floor fd ha thin d194 off163
  have bound : p ≤ 124053 := by
    by_contra! large
    have point (q : ℕ) (qm : q∈T) : weight q ≤ 124055/124054 := by
      have qbig : (124054:ℚ) ≤ q := by exact_mod_cast (show 124054 ≤ q by have := least q qm; omega)
      have pos : (0:ℚ)<q := by linarith
      unfold weight
      field_simp
      linarith
    have mass := Finset.prod_le_prod (fun q (_ : q∈T) => by unfold weight; positivity) point
    rw [Finset.prod_const,count] at mass
    exact (not_lt_of_ge (low.trans mass)) (by norm_num [L])
  have narrow : p ≤ 124021 := by
    by_contra! bottom
    have noPrime (v : ℕ) (bot : 124022 ≤ v) (top : v ≤ 124053) (vp : v.Prime) : False := by
      interval_cases v <;> norm_num1 at vp
    exact noPrime p (by omega) bound (data p mem).1
  refine ⟨p,mem,least,narrow,?_⟩
  rcases raw_least_options hn hS floor fd d194 mem least (data p mem).2 (by omega) with vals|⟨u,um,forms⟩
  · omega
  · have ul := floor u um
    refine ⟨u,um,by omega,?_⟩
    omega

theorem raw_five_or_small_kernel {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    5 ≤ (extras n S).card ∨ ∃u∈S,u ≤ 62011 := by
  by_cases five : 5 ≤ (extras n S).card
  · exact Or.inl five
  have four := four_with_19423 hn hS floor fd ha thin d194 off163
  obtain ⟨_,_,_,_,u,um,ub,_⟩ := raw_four_small_kernel hn hS floor fd ha thin d194 off163 (by omega)
  exact Or.inr ⟨u,um,ub⟩

end OMA.Large128.With19423
end

end

noncomputable section

/- A bounded third repeated prime in the 19423 alternative.

If the repeated-prime product is at most 1+1/10^11, the ordinary prime support up to one trillion
is closed under the odd prime divisors of p+1. The finite product certificate and the seven
possible crossings of that threshold bound the full product strictly below two.
Admissibility then forces a third repeated prime between 25000 and 5*10^20.
-/

/- Weighted kernel-leaf and Mersenne path bounds for the H3 hypotheses of reduction 44122.

The dyadic exponent, the repeated-prime product, the finite Mersenne weights,
the Mersenne tail, and the kernel-leaf weights enter independently.
The coefficient of the modular fiber table is a free rational parameter.
-/


/- Weighted kernel leaves and independent Mersenne weights for the 128-modulo-256 branch. -/

namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

abbrev oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

abbrev FiberData (N : Finset ℕ) (u : ℕ) :=
  u≠0 ∧ u≠1 ∧ ∀r : ℕ, r.Prime → r∣u → r∈N

abbrev KernelLeaf (N : Finset ℕ) (q : ℕ) :=
  2∣q+1 ∧ (q+1)%3=2 ∧ oddPart q≠1 ∧ ∀r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N

abbrev KernelBound (N P : Finset ℕ) (β : ℕ → ℚ) (F : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) → ∏q∈L, β q ≤ F

abbrev MersenneBound (P : Finset ℕ) (β : ℕ → ℚ) (M : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, ∃k : ℕ, q+1=2^k) → ∏q∈L, β q ≤ M

abbrev FiberPoints (u : ℕ) (A : Finset ℕ) :=
  ∀q∈A, (q+1)%3=2 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u

abbrev FiberBound (N P : Finset ℕ) (β x : ℕ → ℚ) :=
  ∀u : ℕ, FiberData N u → 3≤u → u%3≠0 → ∀A : Finset ℕ, A⊆P →
    FiberPoints u A → ∏q∈A, β q ≤ 1+x u

abbrev EdgeBound (N P : Finset ℕ) (β : ℕ → ℚ) :=
  ∀p∈P, ∀c∈P, c∣p+1 →
    (∀d : ℕ, d.Prime → d≠2 → d∉N → d∣p+1 → c≤d) →
    β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c

abbrev Balance (m K K' : ℕ) (P : Finset ℕ) :=
  (2^m+1)*K'*(∏p∈P, (p+1))=2^(m+1)*K*(∏p∈P, p)

theorem fiber_inputs {N : Finset ℕ} (floor : ∀z∈N, 25000≤z) {u : ℕ} (hu : FiberData N u) :
    25001≤u ∧ ¬3∣u ∧ ¬5∣u ∧ ¬7∣u := by
  have le := floor _ (hu.2.2 _ (Nat.minFac_prime hu.2.1) (Nat.minFac_dvd u))
  have upper := Nat.minFac_le (Nat.pos_of_ne_zero hu.1)
  have off {r : ℕ} (rp : r.Prime) (rl : r<25000) : ¬r∣u :=
    fun rd => (not_le_of_gt rl) (floor r (hu.2.2 r rp rd))
  have n2 := off Nat.prime_two (by decide)
  exact ⟨by omega,off Nat.prime_three (by decide),off (by norm_num) (by decide),off (by norm_num) (by decide)⟩

theorem fiber_floor {A : Finset ℕ} {u : ℕ} (ul : 25001≤u) (pts : FiberPoints u A) :
    ∀q∈A,50000≤q := by
  intro q hq
  obtain ⟨_,k,hk,eq⟩ := pts q hq
  have ge : 2^1≤2^k := Nat.pow_le_pow_right (by decide) hk
  have big := Nat.mul_le_mul_right u ge
  omega

theorem product_from_sum {ι : Type*} [DecidableEq ι] (U : Finset ι) (x : ι → ℚ) {D : ℚ}
    (nn : ∀u∈U, 0≤x u) (lt1 : D<1) (mass : ∑u∈U,x u ≤ D) :
    ∏u∈U,(1+x u) ≤ 1/(1-D) := by
  have crude := one_sub_sum_mul_prod_le U x nn
  have pos : 0 ≤ ∏u∈U,(1+x u) := Finset.prod_nonneg fun u hu => by linarith [nn u hu]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1-D≤1-∑u∈U,x u) pos]

/-- An additive bound on the excess of the actual leaf weights gives a direct product bound. -/
theorem nleaf_additive {N P : Finset ℕ} {β : ℕ → ℚ} {D : ℚ} (lt1 : D<1)
    (one : ∀q∈P,1≤β q) (mass : ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) →
      ∑q∈L,(β q-1) ≤ D) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  have h := product_from_sum L (fun q => β q-1)
    (fun q hq => by linarith [one q (sub hq)]) lt1 (mass L sub leaf)
  simpa only [add_sub_cancel] using h

/-- Group the original weights by odd part. A caller may provide a different product
estimate on every fiber or restrict it to the actual simple primes in P. -/
theorem nleaf3 {N P : Finset ℕ} {β x : ℕ → ℚ} {D : ℚ}
    (no3 : 3∉N) (positive : ∀q∈P, 0≤β q) (nn : ∀u, FiberData N u → 0≤x u)
    (lt1 : D<1) (mass : ∀U : Finset ℕ, (∀u∈U, FiberData N u) → ∑u∈U, x u ≤ D)
    (fiber : FiberBound N P β x) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  let U := L.image oddPart
  have data : ∀q∈L, oddPart q≠0 ∧ ¬2∣oddPart q ∧ 1≤(q+1).factorization 2 ∧
      q+1=2^(q+1).factorization 2*oddPart q := by
    intro q hq
    have nz : q+1≠0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 nz).ne',Nat.not_dvd_ordCompl Nat.prime_two nz,
      Nat.prime_two.factorization_pos_of_dvd nz (leaf q hq).1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have actual : ∀u∈U, FiberData N u ∧ 3≤u ∧ u%3≠0 := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨nz,odd,_,_⟩ := data q hq
    obtain ⟨_,_,ne,smooth⟩ := leaf q hq
    have factors : ∀r : ℕ, r.Prime → r∣oddPart q → r∈N := fun r rp rd =>
      smooth r rp (fun e => odd (e ▸ rd)) (rd.trans (Nat.ordCompl_dvd (q+1) 2))
    exact ⟨⟨nz,ne,factors⟩,by omega,fun d => no3 (factors 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero d))⟩
  rw [←Finset.prod_fiberwise_of_maps_to (g:=oddPart) (t:=U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine (Finset.prod_le_prod (g:=fun u : ℕ => 1+x u)
    (fun u _ => Finset.prod_nonneg fun q hq => positive q (sub (Finset.mem_filter.mp hq).1)) ?_).trans
    (product_from_sum U x (fun u hu => nn u (actual u hu).1) lt1 (mass U fun u hu => (actual u hu).1))
  intro u hu
  obtain ⟨du,ul,u3⟩ := actual u hu
  apply fiber u du ul u3 _ (fun q hq => sub (Finset.mem_filter.mp hq).1)
  intro q hq
  obtain ⟨hqL,hqu⟩ := Finset.mem_filter.mp hq
  obtain ⟨_,_,hk,eq⟩ := data q hqL
  exact ⟨(leaf q hqL).2.1,_,hk,by simpa only [hqu] using eq⟩

end OMA.WeightedLeaf128

/- # Products of the simple prime factors in the eightfold dyadic branch -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)



/- Finite sets used to test the ordinary support below one trillion. -/
namespace OMA.Large128.Kernel19423
abbrev T : ℕ := 1000000000000
abbrev w (p : ℕ) : ℚ := 1+1/(p:ℚ)
noncomputable def fixed : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
noncomputable def spent : Finset ℕ := {3,5,7,19,31,607}
noncomputable def free : Finset ℕ := {223,3967,8191,19423}
private def candList : List ℕ := [126943,131071,155383,262111,524221,524287,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8662657,14154247,16248703,16248823,16777183,17325313,28308493,33554167,56616991,67108351,116916223,233803903,259979263,277205023,452936191,519962623,536866807,554410111,616408327,636452863,1039917313,1073733343,1108813087,1272750343,2079833983,2147205121,2147477503,2147483647,3156397303,4159668223,4159700983,5091590143,7246974463,7482616927,8588877823,15454180087,16636749061,16636772863,25251176647,25251178423,33277345663,39449568337,57975799807,57975824383,59860992511,61816720351,68718952447,70955831677,115951599613,119721977887,133110050911,137422045183,137437872127,141911646973,141928988671,231874874353,266186015041,266187984991,266218004677,274810540063,274842255487,274842779647,274842779713,274918075441,325863244831,449199206593,478830393343,515668616257,532372030081,549686607871,567646652977,567712300543,808037652703,834314167327,927606013951,927613313281,957659420671]
noncomputable def candidates : Finset ℕ := candList.toFinset
noncomputable def smallUniverse := fixed ∪ candidates
noncomputable def supportPool := free ∪ candidates
end OMA.Large128.Kernel19423

/- Exact closure of the allowed squarefree odd cofactors below half the cutoff. -/
namespace OMA.Large128.Kernel19423

private def cofList : List ℕ := [1,223,3967,8191,19423,126943,131071,155383,262111,524221,524287,884641,1048447,1048573,1769281,1826593,2031103,2096893,4194271,4331329,7077127,8662657,14154247,16248703,16248823,16777183,17325313,28308289,28308493,29228833,32493697,33554167,34650409,56616991,58450753,67108351,77051041,116901283,116916001,116916223,159093793,233803681,233803903,233831779,259979263,277205023,394549663,452935969,452936191,467607139,503582881,519958657,519962623,536866807,554410111,616404361,616408327,636452863,935322433,1039790113,1039794337,1039917313,1073602561,1073733343,1108813087,1272742153,1272750343,1578199321,1931772511,2079584707,2079833983,2079846529,2146951201,2147205121,2147477503,2147483647,2465613889,2545792033,3018004009,3156397081,3156397303,3623460769,3623487529,3741311809,3863544799,4159189249,4159668223,4159689091,4159700983,4293894211,4294434817,5090981953,5091590143,6312793939,7018737727,7246094431,7246974463,7482579241,7482616927,8057385601,8318374531,8587829377,8588861443,8588877823,10181944483,10183226401,12625588993,14492180671,14965162273,15454180087,16636749061,16636764673,16636772863,16638545953,16638673057,17175650563,17182382143,19724784169,20363986081,20366205193,20366433379,25251176647,25251178423,26072317729,28074962809,33273156673,33277345663,34355150881,34355273761,34364744863,34364760319,35477915839,39449568337,39450113569,40727593513,40727952739,52138270369,56149897849,57968747257,57975375649,57975799807,57975824383,59860992511,61816720129,61816720351,64458604801,64459080841,66546186403,66554564641,66555084961,68710170691,68718821377,68718952447,68729516671,70955823487,70955831677,81455031643,81465286921,81465325633,101004770593,112298982463,112299791731,115937437177,115950780511,115951599613,115951664929,119721297961,119721977887,123633454753,133093007521,133093126273,133094109193,133109002339,133109380489,133110050911,137404090531,137420996737,137421389857,137421905953,137422045183,137437511683,137437872127,137458172503,137459037721,137459056921,141911638783,141911646973,141928988449,141928988671,162910840201,162930418459,168254786911,224597837983,224599603297,231873195199,231874137151,231874866163,231874874353,231901429951,231901560799,239413371103,239442535489,247265318401,257834308129,266185888099,266186015041,266187984991,266218004677,266218701313,266218828417,274809491617,274810540063,274841862403,274842181897,274842255427,274842255487,274842517603,274842779647,274842779713,274916189623,274917939481,274918075441,283821500119,283823326489,315598558369,315598877449,315600889129,325821525019,325863225409,325863244831,336509554399,449199206593,463747389661,463748012191,463749773281,463802978209,463805775967,463806656641,478770117823,478826741983,478830393343,478887483169,478888853281]
noncomputable def cofactors : Finset ℕ := cofList.toFinset

private inductive SearchNode where
  | empty
  | fork (key : ℕ) (left right : SearchNode)
  deriving Inhabited

private def SearchNode.find (n : ℕ) : SearchNode → Bool
  | .empty => false
  | .fork v l r => if n = v then true else if n < v then l.find n else r.find n

private def mkTree : ℕ → List ℕ → SearchNode
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | n + 1, a :: as =>
    let xs := a :: as
    let m := xs.length / 2
    match xs.drop m with
    | [] => .empty
    | v :: rs => .fork v (mkTree n (xs.take m)) (mkTree n rs)

private theorem mkTree_sound : ∀ n xs x, (mkTree n xs).find x = true → x ∈ xs
  | 0, _, _, h => by simp [mkTree, SearchNode.find] at h
  | _ + 1, [], _, h => by simp [mkTree, SearchNode.find] at h
  | n + 1, a :: as, x, h => by
    simp only [mkTree] at h
    split at h
    · simp [SearchNode.find] at h
    · rename_i v rs hdrop
      dsimp [SearchNode.find] at h
      by_cases eq : x = v
      · exact eq ▸ List.mem_of_mem_drop (hdrop ▸ List.mem_cons_self ..)
      · by_cases lt : x < v
        · simp only [eq, lt, ↓reduceIte] at h
          exact List.mem_of_mem_take (mkTree_sound n _ x h)
        · simp only [eq, lt, ↓reduceIte] at h
          exact List.mem_of_mem_drop (hdrop ▸ List.mem_cons_of_mem v (mkTree_sound n _ x h))

private def coIndex : SearchNode := mkTree 9 cofList
private def candIndex : SearchNode := mkTree 8 candList
private def poolList : List ℕ := [223,3967,8191,19423] ++ candList

private theorem pool_ok : poolList.toFinset = supportPool := by
  simp [poolList, supportPool, free, candidates]

private abbrev Grow (v : ℕ) := ∀ c ∈ supportPool, ¬ c ∣ v → v * c ≤ T / 2 → v * c ∈ cofactors

private def growthCheck (v : ℕ) : Bool :=
  poolList.all fun c => decide (T / 2 < v * c) || (v % c == 0) || coIndex.find (v * c)

private theorem growth_sound {v : ℕ} (good : growthCheck v = true) : Grow v := by
  intro c mem no small
  have inside : c ∈ poolList := List.mem_toFinset.mp (pool_ok.symm ▸ mem)
  have row := List.all_eq_true.mp good c inside
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at row
  rcases row with (h1 | h2) | h3
  · exact (not_lt_of_ge small h1).elim
  · exact (no (Nat.dvd_of_mod_eq_zero h2)).elim
  · exact List.mem_toFinset.mpr (mkTree_sound 9 cofList (v * c) h3)

private def witnessDiv (p : ℕ) : ℕ :=
  let g1 := Nat.gcd p 5005
  if 1 < g1 then g1 else
  let g2 := Nat.gcd p 0x3c90afcd393f7934fcfd04570b5
  if 1 < g2 && g2 < p then g2 else
  Nat.gcd p 0x5c8852c6b77a824e2775fda96d974cacfdc5bd39c94dd461fc39fc9d1c02537b579f338beccec3f4a0f6a61a15f6093af80082c2e29d96c038f64a3fa41ccd6fe7314744dad78093e75884d451177a55e7b75192a2e7816c02c48f349322ba4467e7438bacd9b3b60fc496ddb0f972fe5dfcc16b01cf427f7e38fcf950a8ee979b944678ec425471c179f71001398d51572e69af3d11869dce0615f0e6391c642e8c7e0af56514324812d70e3214d3768b3af38349b625955b

private theorem witnessDiv_dvd (p : ℕ) : witnessDiv p ∣ p := by
  unfold witnessDiv; dsimp only; split_ifs <;> exact Nat.gcd_dvd_left _ _

private abbrev Row (v : ℕ) := ∀ k : Fin 40, let p := 2 ^ k.val * v - 1
  50000 ≤ p → p ≤ T → p % 3 = 1 → (1 < witnessDiv p ∧ witnessDiv p < p ∧ witnessDiv p ∣ p) ∨ p ∈ candidates

private def rowLoop : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, pv =>
    let p := pv - 1
    if T < p then true else
    ((!(50000 ≤ p && p % 3 == 1)) ||
     (let d := witnessDiv p; 1 < d && d < p) ||
     candIndex.find p) && rowLoop k (2 * pv)

private theorem rowLoop_sound : ∀ n pv k, k < n → rowLoop n pv = true →
    let p := 2 ^ k * pv - 1
    50000 ≤ p → p ≤ T → p % 3 = 1 → (1 < witnessDiv p ∧ witnessDiv p < p ∧ witnessDiv p ∣ p) ∨ p ∈ candidates
  | 0, _, _, hk, _ => (Nat.not_lt_zero _ hk).elim
  | n + 1, pv, k, hk, hok => by
    dsimp [rowLoop] at hok
    by_cases hT : T < pv - 1
    · intro p hp1 hp2 _
      have h1 : pv ≤ 2 ^ k * pv := Nat.le_mul_of_pos_left pv (Nat.two_pow_pos k)
      omega
    · simp only [hT, ↓reduceIte, Bool.and_eq_true] at hok
      cases k with
      | zero =>
        simp only [pow_zero, one_mul]
        intro hp1 hp2 hp3
        rcases Bool.or_eq_true_iff.mp hok.1 with h1 | h2
        · rcases Bool.or_eq_true_iff.mp h1 with hbad | hdiv
          · simp at hbad; omega
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdiv
            exact Or.inl ⟨hdiv.1, hdiv.2, witnessDiv_dvd _⟩
        · exact Or.inr (List.mem_toFinset.mpr (mkTree_sound 8 candList _ h2))
      | succ k =>
        have ih := rowLoop_sound n (2 * pv) k (Nat.lt_of_succ_lt_succ hk) hok.2
        have hpow : 2 ^ (k + 1) * pv = 2 ^ k * (2 * pv) := by ring
        simpa only [hpow] using ih

private theorem all_cof_ok : cofList.all (fun v => growthCheck v && rowLoop 40 v) = true := by
  decide +kernel

theorem grow {v : ℕ} (m : v ∈ cofactors) : Grow v :=
  growth_sound (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_cof_ok v (List.mem_toFinset.mp m))).1

theorem rows {v : ℕ} (m : v ∈ cofactors) : Row v := fun k =>
  rowLoop_sound 40 v k.val k.isLt
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_cof_ok v (List.mem_toFinset.mp m))).2

theorem co_one : 1 ∈ cofactors := List.mem_toFinset.mpr (by decide +kernel)
end OMA.Large128.Kernel19423

/- All ordinary primes up to the cutoff belong to the finite support table. -/
namespace OMA.Large128.Kernel19423

structure Forest (N P : Finset ℕ) : Prop where
  primes : ∀p∈P,p.Prime ∧ p≠2
  inside : fixed⊆P
  small : ∀p∈P,p<50000 → p∈fixed
  floor : ∀z∈N, 500000000000≤z
  child : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,c∣p+1 → c∈P
  unique : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q
  square : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,¬c*c∣p+1

private theorem smooth_cofactor {u : ℕ} (pos : 0<u) (bound : u≤T/2)
    (allowed : ∀r : ℕ,r.Prime → r∣u → r∈supportPool ∧ ¬r*r∣u) : u∈cofactors := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases one : u=1
    · exact one ▸ co_one
    obtain ⟨p,pp,k,eq⟩ := Nat.exists_prime_and_dvd one
    have kpos : 0<k := by
      by_contra! nz
      have zero : k=0 := by omega
      simp only [zero,Nat.mul_zero] at eq
      omega
    have kl : k<u := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kpos
    have pk : p∣u := ⟨k,eq⟩
    have ku : k∣u := ⟨p,by rw [eq,mul_comm]⟩
    have permitted := allowed p pp pk
    have nor : ¬p∣k := fun d => permitted.2 (eq ▸ Nat.mul_dvd_mul_left p d)
    have m := ih k kl kpos (by omega) (fun r rp rd =>
      ⟨(allowed r rp (rd.trans ku)).1,fun rr => (allowed r rp (rd.trans ku)).2 (rr.trans ku)⟩)
    have e : k*p=u := by rw [eq,mul_comm]
    simpa only [e] using (grow m p permitted.1 nor (e ▸ bound))

private theorem unspent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (above : 50000≤p) (pr : c.Prime) (odd : c≠2) (off : c∉N) (dvd : c∣p+1) :
    c∉spent := by
  intro cm
  have cert : ∀r∈spent,∃s∈fixed,r∣s+1 ∧ s<50000 := by decide +kernel
  obtain ⟨s,sm,sd,sl⟩ := cert c cm
  have eq := F.unique c pr odd off p pm s (F.inside sm) dvd sd
  omega

theorem small_covered {N P : Finset ℕ} (F : Forest N P) (p : ℕ) (pm : p∈P) (cap : p≤T) :
    p∈smallUniverse := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases low : p<50000
    · exact Finset.mem_union_left _ (F.small p pm low)
    have above : 50000≤p := by omega
    obtain ⟨pp,p2⟩ := F.primes p pm
    obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
    have up : 0<u := by
      have parity := Nat.odd_iff.mp odd
      omega
    have kp : 0<k := by
      by_contra! bad
      have zero : k=0 := by omega
      rw [zero,pow_zero,one_mul] at eq
      have := Nat.odd_iff.mp odd
      have := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
      omega
    have le2 : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) kp)
    have doubled := Nat.mul_le_mul_right u le2
    have ul : u≤T/2 := by change p≤1000000000000 at cap; change u≤500000000000; omega
    have du : u∣p+1 := ⟨2^k,by rw [eq,mul_comm]⟩
    have ordfac (r : ℕ) (pr : r.Prime) (rd : r∣u) :
        r∈supportPool ∧ ¬r*r∣u := by
      have r2 : r≠2 := fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (h ▸ rd))
      have rl := Nat.le_of_dvd up rd
      have exclude : r∉N := by
        intro rm
        have hi := F.floor r rm
        change u≤500000000000 at ul
        have e : r=500000000000 := by omega
        have parity := Nat.odd_iff.mp (pr.odd_of_ne_two r2)
        omega
      have step := rd.trans du
      have mem := F.child r pr r2 exclude p pm step
      have small := ih r (by omega) mem (by omega)
      have spentOut := unspent F pm above pr r2 exclude step
      have supp : r∈supportPool := by
        rcases Finset.mem_union.mp small with base|more
        · exact Finset.mem_union_left _ ((by decide : ∀q∈fixed,q∉spent → q∈free) r base spentOut)
        · exact Finset.mem_union_right _ more
      exact ⟨supp, fun rr => F.square r pr r2 exclude p pm (rr.trans du)⟩
    have uok := smooth_cofactor up ul ordfac
    have ksmall : k<40 := by
      by_contra! high
      have hpow := Nat.pow_le_pow_right (n:=2) (by decide) high
      have hmul := Nat.mul_le_mul_left (2^k) (by omega : 1≤u)
      norm_num at hpow
      change p≤1000000000000 at cap
      omega
    have res : p%3=1 := by
      have notplus : ¬3∣p+1 := fun d => unspent F pm above Nat.prime_three (by decide) (by
        intro yes; have := F.floor 3 yes; omega) d (by decide)
      have notp : ¬3∣p := fun d => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
        omega
      omega
    have row := rows uok ⟨k,ksmall⟩
    have back : 2^k*u-1=p := by omega
    change 50000≤2^k*u-1 → 2^k*u-1≤T → (2^k*u-1)%3=1 →
      _ ∨ 2^k*u-1∈candidates at row
    rw [back] at row
    rcases row above cap res with ⟨gt,lt,dv⟩|mem
    · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
    · exact Finset.mem_union_right _ mem

end OMA.Large128.Kernel19423

/- An injective ordinary parent map has at most one escaping path per finite root. -/
namespace OMA.Large128.Kernel19423

theorem crossing_card (A C : Finset ℕ) (g : ℕ → ℕ) (separate : Disjoint C A)
    (cross : ∀p∈C,g p∈A)
    (unique : ∀p∈C∪A,∀q∈C∪A,g p∈A → g p=g q → p=q) :
    C.card ≤ (A.filter (fun p => g p∉A)).card := by
  let I := A.filter fun p => g p∈A
  have maps : Set.MapsTo g (C∪I : Finset ℕ) A := by
    intro p hp
    rcases Finset.mem_union.mp hp with c|i
    · exact cross p c
    · exact (Finset.mem_filter.mp i).2
  have sub : C∪I⊆C∪A := by
    intro p hp
    rcases Finset.mem_union.mp hp with c|i
    · exact Finset.mem_union_left _ c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp i).1
  have inj : ((C∪I : Finset ℕ) : Set ℕ).InjOn g := fun p hp q hq e =>
    unique p (sub hp) q (sub hq) (maps hp) e
  have bound := Finset.card_le_card_of_injOn g maps inj
  have dj : Disjoint C I := separate.mono_right (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint dj] at bound
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun p => g p∈A)
  change I.card+(A.filter (fun p => g p∉A)).card=A.card at split
  omega

noncomputable def mersenneRoots : Finset ℕ := {3,7,31,8191,131071,524287,2147483647}

private noncomputable def obstacle (k : ℕ) : ℕ :=
  if 2∣k then 3 else if 3∣k then 7 else if 5∣k then 31 else if 7∣k then 127
  else if k=11 then 23 else if k=23 then 47 else if k=29 then 233 else 223

private theorem finite : ∀k : Fin 40, 2^(k:ℕ)-1∈insert 127 mersenneRoots ∨ 2^(k:ℕ)-1<2 ∨
    (1<obstacle k ∧ obstacle k<2^(k:ℕ)-1 ∧ obstacle k∣2^(k:ℕ)-1) := by decide +kernel

theorem small_mersenne {p k : ℕ} (pp : p.Prime) (cut : p≤T) (off : p≠127) (eq : p+1=2^k) :
    p∈mersenneRoots := by
  have kl : k<40 := by
    by_contra! high
    have big := Nat.pow_le_pow_right (n:=2) (by decide) high
    norm_num at big
    change p≤1000000000000 at cut
    omega
  have e : 2^k-1=p := by omega
  have row := finite ⟨k,kl⟩
  change 2^k-1∈insert 127 mersenneRoots ∨ 2^k-1<2 ∨ (1<obstacle k ∧ obstacle k<2^k-1 ∧ obstacle k∣2^k-1) at row
  rw [e] at row
  rcases row with mem|lo|⟨lb,ub,dv⟩
  · exact (Finset.mem_insert.mp mem).resolve_left off
  · exact (not_lt_of_ge pp.two_le lo).elim
  · rcases (Nat.dvd_prime pp).mp dv with one|self <;> omega

end OMA.Large128.Kernel19423

/- The selected ordinary child map and the seven roots below the cutoff. -/
namespace OMA.Large128.Kernel19423
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le)

abbrev Chosen (N : Finset ℕ) (g : ℕ → ℕ) :=
  ∀p : ℕ, g p∣p+1 ∧
    (g p=1 → ∀c : ℕ,c.Prime → c≠2 → c∣p+1 → c∈N) ∧
    (g p≠1 → (g p).Prime ∧ g p≠2 ∧ g p∉N) ∧
    (∀c : ℕ,c.Prime → c≠2 → c∉N → c∣p+1 → g p≤c)

abbrev smallPart (P : Finset ℕ) := P.filter (fun p => p≤T)
abbrev largePart (P : Finset ℕ) := P.filter (fun p => ¬p≤T)

theorem off_small_factor {N P : Finset ℕ} (F : Forest N P) {p r : ℕ} (pm : p∈P) (cut : p≤T)
    (rp : r.Prime) (r2 : r≠2) (step : r∣p+1) : r∉N := by
  have lim := two_mul_le rp r2 (F.primes p pm).1 (F.primes p pm).2 step
  intro rm
  have big := F.floor r rm
  change p≤1000000000000 at cut
  have er : r=500000000000 := by omega
  have parity := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  omega

theorem chosen_ne_one {N P : Finset ℕ} (F : Forest N P) {u : ℕ} (m : u∈P) : u≠1 := by
  rintro rfl
  exact Nat.not_prime_one (F.primes _ m).1

theorem cap_child {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (pm : p∈P) (cp : g p∈P) : g p<p := by
  obtain ⟨pr,odd,_⟩ := (hg p).2.2.1 (chosen_ne_one F cp)
  have le := two_mul_le pr odd (F.primes p pm).1 (F.primes p pm).2 (hg p).1
  have pos := pr.two_le
  omega

theorem distinct_children {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g)
    {p q : ℕ} (pm : p∈P) (qm : q∈P) (cp : g p∈P) (eq : g p=g q) : p=q := by
  obtain ⟨pr,odd,out⟩ := (hg p).2.2.1 (chosen_ne_one F cp)
  exact F.unique _ pr odd out p pm q qm (hg p).1 (eq ▸ (hg q).1)

theorem kernel_factors {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (pm : p∈P) (root : g p∉P) : ∀r : ℕ,r.Prime → r≠2 → r∣p+1 → r∈N := by
  by_cases one : g p=1
  · exact (hg p).2.1 one
  obtain ⟨pr,odd,out⟩ := (hg p).2.2.1 one
  exact (root (F.child _ pr odd out p pm (hg p).1)).elim

theorem root_below {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (m : p∈smallPart P) (stop : g p∉smallPart P) : p∈mersenneRoots := by
  obtain ⟨pm,cut⟩ := Finset.mem_filter.mp m
  have no : g p∉P := fun cp => stop (Finset.mem_filter.mpr ⟨cp,(cap_child F hg pm cp).le.trans cut⟩)
  have only := kernel_factors F hg pm no
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
  have one : u=1 := by
    by_contra ne
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd ne
    have r2 : r≠2 := fun e => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (e ▸ rd))
    have step : r∣p+1 := rd.trans ⟨2^k,by rw [eq,mul_comm]⟩
    exact off_small_factor F pm cut rp r2 step (only r rp r2 step)
  have np : p≠127 := fun eq => (by decide : 127∉fixed) (eq ▸ F.small p pm (by omega))
  apply small_mersenne (F.primes p pm).1 cut np (k:=k)
  simpa only [one,mul_one] using eq

theorem at_most_seven_crossings {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g)
    {C : Finset ℕ} (large : C⊆largePart P) (touch : ∀p∈C,g p∈smallPart P) : C.card≤7 := by
  have outside : Disjoint C (smallPart P) := Finset.disjoint_left.mpr (fun _ hC hs =>
    (Finset.mem_filter.mp (large hC)).2 (Finset.mem_filter.mp hs).2)
  have inP : C∪smallPart P⊆P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact (Finset.mem_filter.mp (large h)).1
    · exact (Finset.mem_filter.mp h).1
  have bound := crossing_card (smallPart P) C g outside touch
    (fun _ hp _ hq cp eq => distinct_children F hg (inP hp) (inP hq) (Finset.mem_filter.mp cp).1 eq)
  have span : (smallPart P).filter (fun q => g q∉smallPart P) ⊆ mersenneRoots := fun p hp =>
    root_below F hg (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  exact bound.trans ((Finset.card_le_card span).trans (by decide : mersenneRoots.card≤7))

end OMA.Large128.Kernel19423

/- Quantitative effects of a kernel product at most one plus one hundred-billionth. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem ratio_tiny {N Z : Finset ℕ} (hZ : Z⊆N) (hNb : ∀z∈N, 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) :
    ∏z∈Z,(1+1/(z:ℚ)^2) ≤ 1+1/12500000000000000 := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (25000 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 125000 * (5 / (z : ℚ)) = 1 / 25000 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 125000 * (5 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 125000) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

theorem smooth_tiny {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/100000000000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 100000000001 / 100000000000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_tiny {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/500000000000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/100000000000)) :=
      mul_le_mul_of_nonneg_left (smooth_tiny hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/500000000000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_tiny {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/500000000000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/500000000000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_tiny hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)




abbrev epsBound : ℚ := 100000000001/100000000000
abbrev leafCap : ℚ := 1/(1-2*(25000/24999)^2/500000000000)
abbrev kernelCap : ℚ := 1+1/12500000000000000
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

theorem kernel_leaf_bound {N P : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 25000≤z)
    (pp : ∀p∈P,2≤p) (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) :
    KernelBound N P B leafCap := by
  apply nleaf_tiny pr thin (fun p hp => by
    have lb : (2:ℚ)≤p := by exact_mod_cast pp p hp
    exact div_nonneg (by linarith) (by linarith)) (by norm_num : (0:ℚ)≤2) (by norm_num)
  intro u _ ul u3 Q _ pts
  have upper := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11.fiber3 ul u3 Q pts
  refine upper.trans ?_
  have uq : (3:ℚ)≤u := by exact_mod_cast ul
  split_ifs
  · have h : 4/(3*(u:ℚ)-4)≤2/((u:ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  · have h : 2/(3*(u:ℚ)-2)≤2/((u:ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith

theorem very_large {N : Finset ℕ} (positive : ∀z∈N,0<z)
    (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) : ∀z∈N, 500000000000≤z := by
  intro z hz
  have qz : (0:ℚ)<z := by exact_mod_cast positive z hz
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=fun t : ℕ => 1+5/(t:ℚ))
    (Finset.singleton_subset_iff.mpr hz) (fun t _ => by positivity)
    (fun t _ _ => by
      have : (0:ℚ)≤5/(t:ℚ) := by positivity
      linarith)
  rw [Finset.prod_singleton] at cmp
  change _≤100000000001/100000000000 at thin
  have frac : 5/(z:ℚ)≤1/100000000000 := by linarith [cmp.trans thin]
  rw [div_le_iff₀ qz] at frac
  exact_mod_cast (by linarith : (500000000000:ℚ)≤z)

end OMA.Large128.Kernel19423

/- The full tail beyond one trillion, including paths crossing from the ordinary small set. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128 (oddPart)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_child path_bound tail_bound B_step B_anti two_mul_le one_add_le_B)

abbrev mersenneCap : ℚ := ((T:ℚ)+1)/((T:ℚ)-3)
abbrev tailCap : ℚ := B T^7*(leafCap*mersenneCap)

theorem large_product {N P : Finset ℕ} (F : Forest N P) (pr : ∀z∈N,z.Prime)
    (thin : ∏z∈N,(1+5/(z:ℚ)) ≤ epsBound) : ∏p∈largePart P,w p ≤ tailCap := by
  obtain ⟨g,hg⟩ := exists_child N
  change Chosen N g at hg
  let R := largePart P
  let Z := R.filter fun q => g q∉R
  let C := Z.filter fun q => g q∈P
  let L := Z.filter fun q => g q∉P
  have rp : R⊆P := Finset.filter_subset _ _
  have zr : Z⊆R := Finset.filter_subset _ _
  have zl : L⊆Z := Finset.filter_subset _ _
  have zc : C⊆Z := Finset.filter_subset _ _
  have nn : ∀p∈P,0≤B p := by
    intro p hp
    have p2 : (2:ℚ)≤p := by exact_mod_cast (F.primes p hp).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have path : ∏p∈R,w p ≤ ∏q∈Z,B q := path_bound g B R.card R rfl
    (fun p hp => (F.primes p (rp hp)).1.pos)
    (fun _ hp cp => cap_child F hg (rp hp) (rp cp))
    (fun _ hp _ hq cp eq => distinct_children F hg (rp hp) (rp hq) (rp cp) eq)
    (fun p hp => one_add_le_B (F.primes p (rp hp)).1.two_le)
    (fun p hp cp => B_step (F.primes (g p) (rp cp)).1.two_le
      (two_mul_le (F.primes _ (rp cp)).1 (F.primes _ (rp cp)).2 (F.primes _ (rp hp)).1
        (F.primes _ (rp hp)).2 (hg p).1))
  have seven : C.card≤7 := at_most_seven_crossings F hg (Finset.Subset.trans zc zr) (fun p hp => by
    have cm := (Finset.mem_filter.mp hp).2
    have outside := (Finset.mem_filter.mp (zc hp)).2
    exact Finset.mem_filter.mpr ⟨cm,by
      by_contra cut
      exact outside (Finset.mem_filter.mpr ⟨cm,cut⟩)⟩)
  have cross : ∏p∈C,B p ≤ B T^7 := by
    calc ∏p∈C,B p ≤ ∏_p∈C,B T :=
           Finset.prod_le_prod (fun p hp => nn p (rp (zr (zc hp)))) (fun p hp => by
             have no := (Finset.mem_filter.mp (zr (zc hp))).2
             exact B_anti (by decide : 2≤T) (by omega))
         _ = B T^C.card := Finset.prod_const _
         _ ≤ B T^7 := pow_le_pow_right₀ (by norm_num [B,T]) seven
  have kernel := kernel_leaf_bound (fun z hz => ⟨pr z hz, by have := F.floor z hz; omega⟩)
    (fun p hp => (F.primes p hp).1.two_le) thin
  let H := L.filter fun q => oddPart q≠1
  let M := L.filter fun q => ¬oddPart q≠1
  have hr : ∏q∈H,B q ≤ leafCap := by
    apply kernel _ (fun q hq => rp (zr (zl (Finset.mem_filter.mp hq).1)))
    intro q hq
    obtain ⟨lq,ne⟩ := Finset.mem_filter.mp hq
    have qm := rp (zr (zl lq))
    have only := kernel_factors F hg qm (Finset.mem_filter.mp lq).2
    obtain ⟨qpr,q2⟩ := F.primes q qm
    have even : 2∣q+1 := by have := Nat.odd_iff.mp (qpr.odd_of_ne_two q2); omega
    have div : ¬3∣q+1 := fun d => by have := F.floor 3 (only 3 Nat.prime_three (by decide) d); omega
    have no : ¬3∣q := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qpr).mp dv
      have limit := (Finset.mem_filter.mp (zr (zl lq))).2
      change ¬q≤1000000000000 at limit
      omega
    exact ⟨even,by omega,ne,only⟩
  have mrep : ∀q∈M,∃k : ℕ,q+1=2^k := by
    intro q hq
    have one : oddPart q=1 := not_not.mp (Finset.mem_filter.mp hq).2
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*oddPart q=q+1 at eq
    exact ⟨_,by simpa only [one,mul_one] using eq.symm⟩
  have mr : ∏q∈M,B q ≤ mersenneCap := by
    apply tail_bound M.card M T rfl (by decide)
    · intro q hq
      have no := (Finset.mem_filter.mp (zr (zl (Finset.mem_filter.mp hq).1))).2
      omega
    · intro q hq p hp lt
      obtain ⟨k,e⟩ := mrep q hq
      obtain ⟨j,d⟩ := mrep p hp
      have step : k<j := by
        by_contra! no
        have := Nat.pow_le_pow_right (n:=2) (by decide) no
        omega
      have powlim := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
      rw [pow_succ] at powlim
      omega
  have lprod : ∏q∈L,B q ≤ leafCap*mersenneCap := by
    rw [←Finset.prod_filter_mul_prod_filter_not L (fun q => oddPart q≠1) B]
    exact mul_le_mul hr mr
      (Finset.prod_nonneg fun q hq => nn q (rp (zr (zl (Finset.mem_filter.mp hq).1))))
      (by norm_num [leafCap])
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not Z (fun q => g q∈P) B]
  exact mul_le_mul cross lprod (Finset.prod_nonneg fun q hq => nn q (rp (zr (zl hq))))
    (by norm_num [B,T])

end OMA.Large128.Kernel19423

/- Quantitative cardinality and third-prime consequences of admissibility. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem bounded_third {N : Finset ℕ} (gap : ∀z∈N,N.card+3≤z)
    (admissible : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (mass : epsBound < ∏z∈N,(1+5/(z:ℚ))) (first : 59649589127497217∈N) :
    N.card≤954000000 ∧ ∃z∈N,z≠59649589127497217 ∧ z<500000000000000000000 := by
  change (100000000001:ℚ)/100000000000 < _ at mass
  let g := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))-1
  have identity : ∀z∈N, g z=((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ)) := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    have nonzero : (z:ℚ)-2-(N.card:ℚ)≠0 := by linarith
    dsimp [g]
    field_simp
    ring
  have nn : ∀z∈N,0≤g z := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    rw [identity z hz]
    exact div_nonneg (by positivity) (by linarith)
  have card : N.card≤954000000 := by
    by_contra! many
    have big : (954000001:ℚ)≤N.card := by exact_mod_cast many
    have cmp : ∏z∈N,(1+5/(z:ℚ)) ≤ ∏z∈N,(1+(5/954000004)*g z) := by
      apply Finset.prod_le_prod (fun z _ => by positivity)
      intro z hz
      have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
      rw [identity z hz]
      have fac : 1≤(5/954000004:ℚ)*((N.card:ℚ)+3)/5 := by linarith
      have den : 0<(z:ℚ)-2-(N.card:ℚ) := by linarith
      have z0 : 0<(z:ℚ) := by linarith
      have lo : 5/(z:ℚ) ≤ 5/((z:ℚ)-2-(N.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) den (by linarith)
      have prod := mul_le_mul_of_nonneg_right fac (div_nonneg (by norm_num : (0:ℚ)≤5) den.le)
      rw [one_mul] at prod
      calc 1+5/(z:ℚ) ≤ 1+(5/954000004)*((N.card:ℚ)+3)/5*(5/((z:ℚ)-2-(N.card:ℚ))) := by linarith
           _ = 1+5/954000004*(((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ))) := by ring
    have limit := cmp.trans (prod_one_add_mul_le N g (5/954000004) (by norm_num) (by norm_num) nn)
    have raw : ∏z∈N,(1+g z) = ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) :=
      Finset.prod_congr rfl fun z _ => by dsimp [g]; ring
    rw [raw] at limit
    linarith
  refine ⟨card,?_⟩
  by_contra! high
  let E := N.erase 59649589127497217
  have remain : ∑z∈E,5/(z:ℚ) ≤ 954000000*(5/500000000000000000000) := by
    calc ∑z∈E,5/(z:ℚ) ≤ ∑_z∈E,(5/500000000000000000000 : ℚ) := by
           apply Finset.sum_le_sum
           intro z hz
           obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
           exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast high z mem ne)
         _ = (E.card:ℚ)*(5/500000000000000000000) := by simp
         _ ≤ 954000000*(5/500000000000000000000) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le.trans card) (by norm_num)
  have sum : ∑z∈N,5/(z:ℚ) ≤ 5/(59649589127497217:ℚ) + 954000000*(5/500000000000000000000) := by
    rw [←Finset.add_sum_erase N (fun z => 5/(z:ℚ)) first]
    exact add_le_add le_rfl remain
  have up := product_from_sum N (fun z => 5/(z:ℚ)) (fun _ _ => by positivity) (by norm_num) sum
  exact (not_lt_of_ge (up.trans (by norm_num))) mass

end OMA.Large128.Kernel19423

/- Finite ordinary-support bound in the 19423 branch.
The search uses the increasing list in Candidates19423.lean. At each row,
a missing odd prime divisor of p+1 forbids p. Two rows may not use the same
divisor. Retained rows increase the two rational enclosures of the product;
all 20-place roundings and all numerical leaf bounds are checked by the kernel.
-/


namespace OMA.Large128.Kernel19423
open Finset

private abbrev S : ℕ := 100000000000000000000
private abbrev scale (n : ℕ) : ℚ := (n : ℚ) / (S : ℚ)
private abbrev cap : ℚ := 2 / (1 + 28 / 1000000000000)
private abbrev total (A : Finset ℕ) : ℚ := ∏ p ∈ A, w p
private noncomputable def picked (A : Finset ℕ) (xs : List ℕ) : ℚ :=
  (xs.map fun p => if p ∈ A then w p else 1).prod

private theorem one_w (p : ℕ) : 1 ≤ w p := by
  have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  dsimp [w]; linarith

private theorem one_picked (A : Finset ℕ) (xs : List ℕ) : 1 ≤ picked A xs := by
  induction xs with
  | nil => simp [picked]
  | cons p xs ih =>
    simp only [picked, List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (by split <;> first | exact one_w _ | rfl) ih

private theorem scale_hi_mul {p h : ℕ} (hp : 0 < p) :
    scale h * w p ≤ scale ((h * (p + 1) + p - 1) / p) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hnat : h * (p + 1) ≤ p * ((h * (p + 1) + p - 1) / p) := by
    have := Nat.div_add_mod (h * (p + 1) + p - 1) p
    have := Nat.mod_lt (h * (p + 1) + p - 1) hp
    omega
  have hq : (h : ℚ) * ((p : ℚ) + 1) ≤ (p : ℚ) * (((h * (p + 1) + p - 1) / p : ℕ) : ℚ) := by
    exact_mod_cast hnat
  dsimp [scale, w, S]
  rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) by field_simp]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private theorem scale_lo_mul {p lo : ℕ} (hp : 0 < p) :
    scale (lo * (p + 1) / p) ≤ scale lo * w p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hq : (p : ℚ) * ((lo * (p + 1) / p : ℕ) : ℚ) ≤ (lo : ℚ) * ((p : ℚ) + 1) := by
    exact_mod_cast Nat.mul_div_le (lo * (p + 1)) p
  dsimp [scale, w, S]
  rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) by field_simp]
  rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

private def mkTails : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (S, [])
  | p :: xs =>
    let (h, rs) := mkTails xs
    let h' := (h * (p + 1) + p - 1) / p
    (h', (p, h') :: rs)

private theorem mkTails_fst (xs : List ℕ) : (mkTails xs).2.map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [mkTails, ih]

private theorem mkTails_bound (A : Finset ℕ) (xs : List ℕ) (hpos : ∀ p ∈ xs, 0 < p) :
    picked A xs ≤ scale (mkTails xs).1 := by
  induction xs with
  | nil => norm_num [picked, mkTails, scale]
  | cons p xs ih =>
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have ht := ih (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    simp only [picked, List.map_cons, List.prod_cons, mkTails]
    have hw : (if p ∈ A then w p else 1) ≤ w p := by split <;> first | rfl | exact one_w p
    calc (if p ∈ A then w p else 1) * picked A xs
        ≤ w p * scale (mkTails xs).1 := mul_le_mul hw ht (by linarith [one_picked A xs]) (by linarith [one_w p])
      _ = scale (mkTails xs).1 * w p := mul_comm _ _
      _ ≤ scale (((mkTails xs).1 * (p + 1) + p - 1) / p) := scale_hi_mul hp

private noncomputable def box (A : Finset ℕ) (xs : List ℕ) (lo hi : ℕ) : Prop :=
  scale lo * picked A xs ≤ total A ∧ total A ≤ scale hi * picked A xs

private structure Input (A : Finset ℕ) : Prop where
  base : fixed ⊆ A
  inside : A ⊆ smallUniverse
  budget : total A ≤ 2
  closure : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ A
  unique : ∀ c ∈ A, ∀ p ∈ A, ∀ q ∈ A, c ∣ p + 1 → c ∣ q + 1 → p = q

/- Binary exponentiation and Lucas certificates adapted from the Erdős 1052
   prime-index certificates OMA.Eleven47Pow and OMA.Eleven47Pratt. -/
namespace FiniteCapPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      let r := modPow m a fuel (e / 2)
      (r * r * (a ^ (e % 2))) % m

theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) : modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel => simp only [modPow]; split <;> exact Nat.mod_lt _ hm

theorem modPow_modEq (m a fuel e : Nat) (he : e < 2 ^ fuel) :
    modPow m a fuel e ≡ a ^ e [MOD m] := by
  induction fuel generalizing e with
  | zero => simp [show e = 0 by simpa using he, modPow, Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e = 0
    · simp [he0, modPow, Nat.ModEq]
    · have hr := ih (e / 2) (by rw [pow_succ] at he; omega)
      simp only [modPow, if_neg he0]
      calc (modPow m a fuel (e / 2) * modPow m a fuel (e / 2) * a ^ (e % 2)) % m
          ≡ modPow m a fuel (e / 2) * modPow m a fuel (e / 2) * a ^ (e % 2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) [MOD m] := (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a ^ e [MOD m] := by rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2 ^ fuel) :
    modPow m a fuel e = a ^ e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a ^ e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1 < n)
    (power : n - 1 < 2 ^ bits) (decomp : fs.prod = n - 1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n - 1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n - 1) / p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2 ^ bits) : (g : ZMod n) ^ e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using (ZMod.natCast_eq_natCast_iff' (g ^ e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n - 1) power).mpr check.1)
  intro p hp hd
  rw [← decomp] at hd
  obtain ⟨q, hq, d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have notone : modPow n g bits ((n - 1) / p) ≠ 1 := by simpa using List.all_eq_true.mp check.2 p hq
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)

def checkCert (known : List ℕ) (n g : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < n) && decide (n - 1 < 2 ^ 40) && (fs.prod == n - 1) &&
  fs.all (fun p => known.elem p) &&
  (modPow n g 40 (n - 1) == 1) &&
  fs.all (fun p => !(modPow n g 40 ((n - 1) / p) == 1))

def verifyTable (known : List ℕ) : List (ℕ × ℕ × List ℕ) → Option (List ℕ)
  | [] => some known
  | (n, g, fs) :: rest =>
    if checkCert known n g fs then verifyTable (n :: known) rest else none

theorem verifyTable_sound (known : List ℕ) (ts : List (ℕ × ℕ × List ℕ)) (out : List ℕ)
    (hk : ∀ p ∈ known, p.Prime) (hv : verifyTable known ts = some out) :
    ∀ p ∈ out, p.Prime := by
  induction ts generalizing known with
  | nil => simp only [verifyTable, Option.some.injEq] at hv; exact hv ▸ hk
  | cons t rest ih =>
    rcases t with ⟨n, g, fs⟩
    simp only [verifyTable] at hv
    split at hv
    · rename_i hc
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hn : n.Prime := certify n g 40 fs hc.1.1.1.1.1 hc.1.1.1.1.2 hc.1.1.1.2
        (fun p hp => hk p (by simpa using List.all_eq_true.mp hc.1.1.2 p hp))
        ⟨hc.1.2, hc.2⟩
      exact ih (n :: known) (fun p hp => by rcases List.mem_cons.mp hp with rfl | hm; exact hn; exact hk p hm) hv
    · simp at hv

end FiniteCapPratt

private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,43,47,53,59,67,73,89,97,103,137,157,167,179,191,223,239,241,269,337,419,433,643,653,661,743,823,1009,1103,1217,1297,1327,1567,1607]
private def prattTable : List (ℕ × ℕ × List ℕ) := [
  (3499,2,[2,3,11,53]),
  (3761,3,[2,2,2,2,5,47]),
  (3919,3,[2,3,653]),
  (5849,3,[2,2,2,17,43]),
  (6269,2,[2,2,1567]),
  (8737,5,[2,2,2,2,2,3,7,13]),
  (11699,2,[2,5849]),
  (12539,2,[2,6269]),
  (13997,2,[2,2,3499]),
  (23399,17,[2,11699]),
  (26317,6,[2,2,3,3,17,43]),
  (54983,5,[2,37,743]),
  (85331,2,[2,5,7,23,53]),
  (100069,10,[2,2,3,31,269]),
  (262111,13,[2,3,5,8737]),
  (329899,2,[2,3,54983]),
  (335893,2,[2,2,3,23,1217]),
  (524221,2,[2,2,3,5,8737]),
  (524287,3,[2,3,3,3,7,19,73]),
  (847219,2,[2,3,337,419]),
  (1023973,6,[2,2,3,85331]),
  (1048447,5,[2,3,3,7,53,157]),
  (1048573,2,[2,2,3,3,3,7,19,73]),
  (1769281,7,[2,2,2,2,2,2,3,5,19,97]),
  (2015359,3,[2,3,335893]),
  (2031103,3,[2,3,3,3,29,1297]),
  (2096893,2,[2,2,3,3,7,53,157]),
  (4194271,6,[2,3,3,5,29,1607]),
  (5107439,14,[2,7,97,3761]),
  (7077127,3,[2,3,7,167,1009]),
  (8662657,7,[2,2,2,2,2,2,2,3,17,1327]),
  (10239731,2,[2,5,1023973]),
  (14154247,3,[2,3,3,23,179,191]),
  (16248703,3,[2,3,17,241,661]),
  (16777183,3,[2,3,223,12539]),
  (25207009,19,[2,2,2,2,2,3,67,3919]),
  (31577233,11,[2,2,2,2,3,47,13997]),
  (33554167,3,[2,3,239,23399]),
  (56616991,3,[2,3,5,29,59,1103]),
  (67108351,6,[2,3,5,5,17,26317]),
  (116916223,6,[2,3,23,847219]),
  (259979263,3,[2,3,433,100069]),
  (519962623,3,[2,3,43,2015359]),
  (1108813087,3,[2,3,3,29,29,89,823]),
  (1272750343,3,[2,3,643,329899]),
  (2147205121,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737]),
  (3156397303,3,[2,3,103,5107439]),
  (3220877767,3,[2,3,17,31577233]),
  (25251176647,3,[2,3,3,137,10239731]),
  (57975799807,7,[2,3,3,3220877767]),
  (266186015041,13,[2,2,2,2,2,2,3,5,11,25207009])
]
private def usedPrimes : List ℕ := [262111,524221,524287,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8662657,14154247,16248703,16777183,33554167,56616991,67108351,116916223,259979263,519962623,1108813087,1272750343,2147205121,3156397303,25251176647,57975799807,266186015041]
private def freeList : List ℕ := [223,3967,8191,19423]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel

private theorem usedPrimes_ok : ∀ p ∈ usedPrimes, p.Prime ∧ p ≠ 2 := by
  have hv : (FiniteCapPratt.verifyTable smallPrimes prattTable).map
      (fun ks => usedPrimes.all (fun p => ks.elem p && decide (p ≠ 2))) = some true := by
    decide +kernel
  cases h : FiniteCapPratt.verifyTable smallPrimes prattTable with
  | none => simp [h] at hv
  | some ks =>
    simp only [h, Option.map_some, Option.some.injEq] at hv
    have hks := FiniteCapPratt.verifyTable_sound smallPrimes prattTable ks smallPrimes_prime h
    intro p hp
    have h1 := List.all_eq_true.mp hv p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨hks p (by simpa using h1.1), h1.2⟩

private def blocked (p : ℕ) (taken dropped : List ℕ) : Bool :=
  dropped.any (fun c => (p + 1) % c == 0) ||
  taken.any (fun q => (q != p) &&
    (freeList.any (fun c => (p + 1) % c == 0 && (q + 1) % c == 0) ||
     taken.any (fun c => (p + 1) % c == 0 && (q + 1) % c == 0)))

private theorem blocked_sound {A : Finset ℕ} (h : Input A) {p : ℕ} {taken dropped : List ℕ}
    (ht : ∀ q ∈ taken, q ∈ A) (hd : ∀ c ∈ dropped, c ∉ A ∧ c.Prime ∧ c ≠ 2)
    (hb : blocked p taken dropped = true) : p ∉ A := by
  intro hp
  rcases Bool.or_eq_true_iff.mp hb with h1 | h2
  · obtain ⟨c, hc, hmod⟩ := List.any_eq_true.mp h1
    have ⟨hca, hcp, hc2⟩ := hd c hc
    exact hca (h.closure p hp c hcp hc2 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)))
  · obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp h2
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at hq2
    have hne : p ≠ q := Ne.symm hq2.1
    rcases hq2.2 with hf | htk
    · obtain ⟨c, hc, hmc⟩ := List.any_eq_true.mp hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hmc
      have hcA : c ∈ A := h.base ((by decide +kernel : ∀ x ∈ freeList, x ∈ fixed) c hc)
      exact hne (h.unique c hcA p hp q (ht q hq) (Nat.dvd_of_mod_eq_zero hmc.1) (Nat.dvd_of_mod_eq_zero hmc.2))
    · obtain ⟨c, hc, hmc⟩ := List.any_eq_true.mp htk
      simp only [Bool.and_eq_true, beq_iff_eq] at hmc
      exact hne (h.unique c (ht c hc) p hp q (ht q hq) (Nat.dvd_of_mod_eq_zero hmc.1) (Nat.dvd_of_mod_eq_zero hmc.2))

private def dfs (lo hi : ℕ) (taken dropped : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (2 * S < lo) || decide (hi * S * 1000000000028 ≤ 2 * 1000000000000 * S * S)
  | (p, ht) :: xs =>
    if 2 * S < lo then true
    else if hi * ht * 1000000000028 ≤ 2 * 1000000000000 * S * S then true
    else
      let dropped' := if usedPrimes.elem p then p :: dropped else dropped
      dfs lo hi taken dropped' xs &&
      (blocked p taken dropped ||
        dfs (lo * (p + 1) / p) ((hi * (p + 1) + p - 1) / p) (p :: taken) dropped xs)

private theorem over_budget_nat {A : Finset ℕ} {xs : List ℕ} {lo hi : ℕ}
    (hb : box A xs lo hi) (hbud : total A ≤ 2) (hl : 2 * S < lo) : total A ≤ cap := by
  have h2 : (2 : ℚ) < scale lo := by
    dsimp [scale, S]; rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast hl
  have hmin := le_mul_of_one_le_right (show 0 ≤ scale lo by dsimp [scale]; positivity) (one_picked A xs)
  exact (not_lt_of_ge hbud (h2.trans_le (hmin.trans hb.1))).elim

private theorem below_cap_nat {A : Finset ℕ} {xs : List ℕ} {lo hi ht : ℕ}
    (hb : box A xs lo hi) (htail : picked A xs ≤ scale ht)
    (hc : hi * ht * 1000000000028 ≤ 2 * 1000000000000 * S * S) : total A ≤ cap := by
  have hbound : scale hi * scale ht ≤ cap := by
    have hq : (hi : ℚ) * (ht : ℚ) * 1000000000028 ≤ 2 * 1000000000000 * (S : ℚ) * (S : ℚ) := by
      exact_mod_cast hc
    dsimp [scale, cap, S] at hq ⊢
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact hb.2.trans ((mul_le_mul_of_nonneg_left htail (by dsimp [scale]; positivity)).trans hbound)

private theorem dfs_sound {A : Finset ℕ} (h : Input A) (xs : List ℕ) (hpos : ∀ p ∈ xs, 0 < p)
    (lo hi : ℕ) (taken dropped : List ℕ)
    (ht : ∀ q ∈ taken, q ∈ A) (hd : ∀ c ∈ dropped, c ∉ A ∧ c.Prime ∧ c ≠ 2)
    (hb : box A xs lo hi)
    (hok : dfs lo hi taken dropped (mkTails xs).2 = true) : total A ≤ cap := by
  induction xs generalizing lo hi taken dropped with
  | nil =>
    simp only [mkTails, dfs, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with hl | hc
    · exact over_budget_nat hb h.budget hl
    · exact below_cap_nat hb (by norm_num [picked, scale]) hc
  | cons p xs ih =>
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have hxs_pos : ∀ q ∈ xs, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    have htail := mkTails_bound A (p :: xs) hpos
    simp only [mkTails, dfs] at hok htail
    by_cases hl : 2 * S < lo
    · exact over_budget_nat hb h.budget hl
    · simp only [hl, ↓reduceIte] at hok
      by_cases hc : hi * (((mkTails xs).1 * (p + 1) + p - 1) / p) * 1000000000028 ≤ 2 * 1000000000000 * S * S
      · exact below_cap_nat hb htail hc
      · simp only [hc, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hok
        by_cases hmem : p ∈ A
        · rcases hok.2 with hbl | hrec
          · exact (blocked_sound h ht hd hbl hmem).elim
          · have hb' : box A xs (lo * (p + 1) / p) ((hi * (p + 1) + p - 1) / p) := by
              have hnonneg : 0 ≤ picked A xs := le_trans (by norm_num) (one_picked A xs)
              have hb1 := hb
              simp only [box, picked, List.map_cons, List.prod_cons, if_pos hmem, ← mul_assoc] at hb1
              exact ⟨(mul_le_mul_of_nonneg_right (scale_lo_mul hp) hnonneg).trans hb1.1,
                hb1.2.trans (mul_le_mul_of_nonneg_right (scale_hi_mul hp) hnonneg)⟩
            exact ih hxs_pos _ _ (p :: taken) dropped
              (fun q hq => by rcases List.mem_cons.mp hq with rfl | hm; exact hmem; exact ht q hm)
              hd hb' hrec
        · have hb' : box A xs lo hi := by
            simpa only [box, picked, List.map_cons, List.prod_cons, if_neg hmem, one_mul] using hb
          have hd' : ∀ c ∈ (if usedPrimes.elem p then p :: dropped else dropped), c ∉ A ∧ c.Prime ∧ c ≠ 2 := by
            by_cases hu : usedPrimes.elem p = true
            · simp only [hu, ↓reduceIte]
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hm
              · exact ⟨hmem, usedPrimes_ok c (by simpa using hu)⟩
              · exact hd c hm
            · rw [if_neg hu]; exact hd
          exact ih hxs_pos lo hi taken _ ht hd' hb' hok.1

private theorem dfs_ok :
    dfs 199995163057540127195 199995163057540127196 [] [] (mkTails candList).2 = true := by
  decide +kernel

private theorem starting_box {A : Finset ℕ} (h : Input A) :
    box A candList 199995163057540127195 199995163057540127196 := by
  let term (p : ℕ) : ℚ := if p ∈ A then w p else 1
  have covered : smallUniverse.filter (fun p => p ∈ A) = A := by
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨h.inside hp, hp⟩⟩
  have hfixed : ∏ p ∈ fixed, term p = ∏ p ∈ fixed, w p :=
    Finset.prod_congr rfl fun p hp => if_pos (h.base hp)
  have disjoint : Disjoint fixed candidates := by decide +kernel
  have hu : total A = (∏ p ∈ fixed, w p) * picked A candList := by
    calc total A = ∏ p ∈ smallUniverse, term p := by
          dsimp [total, term]; rw [← Finset.prod_filter, covered]
      _ = (∏ p ∈ fixed, term p) * ∏ p ∈ candidates, term p := Finset.prod_union disjoint
      _ = _ := congrArg₂ (· * ·) hfixed (List.prod_toFinset term (l := candList) (by decide +kernel))
  have low : scale 199995163057540127195 ≤ ∏ p ∈ fixed, w p := by decide +kernel
  have high : (∏ p ∈ fixed, w p) ≤ scale 199995163057540127196 := by decide +kernel
  have pos := le_trans (by norm_num : (0 : ℚ) ≤ 1) (one_picked A candList)
  exact ⟨hu ▸ mul_le_mul_of_nonneg_right low pos, hu ▸ mul_le_mul_of_nonneg_right high pos⟩

/- Any admissible ordinary subproduct at most two leaves an explicit gap below two. -/
theorem finite_cap {A : Finset ℕ}
    (base : fixed ⊆ A) (inside : A ⊆ smallUniverse)
    (budget : (∏ p ∈ A, w p) ≤ 2)
    (closure : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ A)
    (unique : ∀ c ∈ A, ∀ p ∈ A, ∀ q ∈ A, c ∣ p + 1 → c ∣ q + 1 → p = q) :
    (∏ p ∈ A, w p) ≤ 2 / (1 + 28 / 1000000000000) :=
  dfs_sound ⟨base, inside, budget, closure, unique⟩ candList
    (by decide +kernel : ∀ p ∈ candList, 0 < p) _ _ [] [] (by simp) (by simp)
    (starting_box ⟨base, inside, budget, closure, unique⟩) dfs_ok

end OMA.Large128.Kernel19423

/- A third repeated prime in the branch with 19423. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le facts K_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem simple_exponent {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pr : q.Prime) (odd : q≠2) (qn : q∣n) (simple : q∉S) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd h.2.ne' qn
  by_contra bad
  exact simple ((hS q).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

private theorem balance_value {m K K' : ℕ} {P : Finset ℕ} (hK0 : 0<K)
    (hpos : ∀p∈P,0<p) (E : Balance m K K' P) :
    (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏p∈P,w p)=2 := by
  have hKq : (0:ℚ)<K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  exact hEq

theorem mass_forced {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (size : ∀z∈N,25000≤z)
    (ordinary : ∀p∈P,p∉N)
    (budget : (∏p∈smallPart P,w p)≤2) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : ((K':ℚ)/K) ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) : False := by
  have small_sub : smallPart P⊆P := Finset.filter_subset _ _
  have base : fixed⊆smallPart P := by
    intro p hp
    have bound : ∀q∈fixed,q≤T := by decide +kernel
    exact Finset.mem_filter.mpr ⟨F.inside hp,bound p hp⟩
  have inside : smallPart P⊆smallUniverse := fun p hp =>
    small_covered F p (small_sub hp) (Finset.mem_filter.mp hp).2
  have closure : ∀p∈smallPart P,∀c : ℕ,c.Prime → c≠2 → c∣p+1 → c∈smallPart P := by
    intro p hp c cp c2 step
    obtain ⟨pm,cut⟩ := Finset.mem_filter.mp hp
    have out := off_small_factor F pm cut cp c2 step
    have le := two_mul_le cp c2 (F.primes p pm).1 (F.primes p pm).2 step
    exact Finset.mem_filter.mpr ⟨F.child c cp c2 out p pm step,by omega⟩
  have unique : ∀c∈smallPart P,∀p∈smallPart P,∀q∈smallPart P,c∣p+1 → c∣q+1 → p=q := by
    intro c hc p hp q hq d e
    have cm := small_sub hc
    exact F.unique c (F.primes c cm).1 (F.primes c cm).2 (ordinary c cm) p (small_sub hp) q (small_sub hq) d e
  have low := finite_cap base inside budget closure unique
  have high := large_product F (fun z hz => (hN z hz).1) thin
  have product : (∏p∈P,w p) ≤ (2/(1+28/1000000000000))*tailCap := by
    rw [←Finset.prod_filter_mul_prod_filter_not P (fun p => p≤T) w]
    exact mul_le_mul low high (Finset.prod_nonneg fun p _ => by dsimp [w]; positivity) (by norm_num)
  have kr := ratio.trans (ratio_tiny (Z:=N) Finset.Subset.rfl size thin)
  have dy : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^128 := by
    have pow : (2:ℚ)^128 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) pow)
  have eq := balance_value (K_pos hN hK) (fun p hp => (F.primes p hp).1.pos) E
  have combined : 2 ≤ (1+1/(2:ℚ)^128)*kernelCap*((2/(1+28/1000000000000))*tailCap) := by
    apply le_trans eq.ge
    exact mul_le_mul (mul_le_mul dy kr (by positivity) (by positivity)) product
      (Finset.prod_nonneg fun p _ => by dsimp [w]; positivity) (by norm_num [kernelCap])
  exact (not_lt_of_ge combined) (by decide +kernel)

/-- The raw 19423 assumptions force positive kernel mass and a third repeated prime. -/
theorem actual {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈N,25000≤z ∧ N.card+3≤z) (fd : ∀p∈Mass.fixed,p∣n)
    (phase : padicValNat 2 n%256=128)
    (adm : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (first : 59649589127497217∈N)
    (localPrimes : ∀r : ℕ,r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈insert 19423 Mass.fixed) (d19423 : 19423∣n) :
    (epsBound < ∏z∈N,(1+5/(z:ℚ))) ∧ N.card≤954000000 ∧
      ∃z∈N,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z≠59649589127497217 ∧ z<500000000000000000000 := by
  have hm : 128≤padicValNat 2 n := by omega
  have two : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨K,K',P,pr,hK,_,ratio,E,mem⟩ := setup7 h hS two
  have eq : fixed=insert 19423 Mass.fixed := by decide +kernel
  have cert : ∀p∈fixed,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inside : fixed⊆P := by
    intro p hp
    obtain ⟨pp,p2,cut⟩ := cert p hp
    rw [eq] at hp
    have pn : p∣n := (Finset.mem_insert.mp hp).elim (fun v => v ▸ d19423) (fd p)
    exact (mem p).mpr ⟨pp,p2,pn,fun ins => (not_le_of_gt cut) (size p ins).1⟩
  have low : ∀p∈P,p<50000 → p∈fixed := by
    intro p hp cut
    obtain ⟨pp,p2,pn,notN⟩ := (mem p).mp hp
    exact eq ▸ localPrimes p pp p2 pn (simple_exponent h hS pp p2 pn notN) cut
  have low_product : (∏p∈smallPart P,w p) ≤ 2 := by
    have sub : smallPart P⊆P := Finset.filter_subset _ _
    have cap := Mass.product_simple_le_two (X:=smallPart P) h (fun p hp => by
      obtain ⟨pp,p2,pn,out⟩ := (mem p).mp (sub hp)
      exact ⟨pp,pn,simple_exponent h hS pp p2 pn out⟩)
    refine le_of_eq_of_le (Finset.prod_congr rfl fun p hp => ?_) cap
    have pos : (0:ℚ)<p := by exact_mod_cast (pr p (sub hp)).1.pos
    dsimp [w,Mass.weight]
    field_simp
    ring
  have forced : epsBound < ∏z∈N,(1+5/(z:ℚ)) := by
    by_contra! thin
    obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts pr hK E
    have F : Forest N P := ⟨pr,inside,low,very_large (fun z hz => ((hS z).mp hz).1.pos) thin,child,unique,square⟩
    exact mass_forced F (fun z hz => ⟨((hS z).mp hz).1,le_trans (by decide) (size z hz).1,
       (size z hz).2⟩) (fun z hz => (size z hz).1) (fun p hp => ((mem p).mp hp).2.2.2)
       low_product hK ratio E hm thin
  obtain ⟨card,z,hz,ne,cut⟩ := bounded_third (fun p hp => (size p hp).2) adm forced first
  exact ⟨forced,card,z,hz,((hS z).mp hz).1,((hS z).mp hz).2.2,(size z hz).1,ne,cut⟩

end OMA.Large128.Kernel19423

/- The literal H4 antecedent of the split forces a third repeated prime. -/

end

noncomputable section

/- Rank-sensitive bounds for an additional repeated prime in the 19423 branch. -/
namespace OMA.Large128.Refined19423
open Finset OMA.Large128.Kernel19423

abbrev firstPrime : ℕ := 59649589127497217
abbrev secondPrime : ℕ := 5704689200685129054721
noncomputable def core : Finset ℕ := {firstPrime,secondPrime}

private theorem pieces {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S) :
    core⊆S ∧ core.card=2 ∧ (S\core)∪core=S :=
  ⟨insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩,by decide,
    sdiff_union_of_subset (insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩)⟩

theorem rank_cut {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S)
    (mass : epsBound<∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S\core,z≤500004191228*(S.card-2) := by
  classical
  let T:=S\core
  let wt := fun z : ℕ => (1:ℚ)+5/(z:ℚ)
  obtain ⟨sub,size,joined⟩ := pieces pS qS
  have count : T.card=S.card-2 := by rw [card_sdiff_of_subset sub,size]
  have prod : (∏z∈S,wt z)=(∏z∈T,wt z)*(∏z∈core,wt z) := by
    rw [←prod_union sdiff_disjoint,joined]
  change epsBound<∏z∈S,wt z at mass
  rw [prod] at mass
  have nz : 0<T.card := by
    by_contra! h
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [empty,prod_empty,one_mul] at mass
    exact (by decide +kernel : ¬epsBound<∏z∈core,(1+5/(z:ℚ))) mass
  change ∃z∈T,z≤500004191228*(S.card-2)
  rw [←count]
  by_contra! large
  have tpos : (0:ℚ)<T.card := by exact_mod_cast nz
  have per (z : ℕ) (mem : z∈T) :
      5/(z:ℚ)≤5/(500004191228*(T.card:ℚ)) := by
    have bound : (500004191228:ℚ)*T.card≤z := by exact_mod_cast (large z mem).le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) bound
  have total : (∑z∈T,5/(z:ℚ)) ≤ 5/500004191228 := by
    calc
      _ ≤ ∑_z∈T,5/(500004191228*(T.card:ℚ)) := sum_le_sum per
      _ = _ := by rw [sum_const,nsmul_eq_mul];field_simp
  have cap := OMA.WeightedLeaf128.product_from_sum T (fun z => 5/(z:ℚ))
    (fun _ _ => by positivity) (by norm_num : (5:ℚ)/500004191228<1) total
  have sign : 0≤∏z∈core,wt z := prod_nonneg (fun _ _ => by dsimp [wt];positivity)
  have endp : (1/(1-5/500004191228))*(∏z∈core,(1+5/(z:ℚ))) ≤ epsBound := by decide +kernel
  exact (not_lt_of_ge endp) (mass.trans_le (mul_le_mul_of_nonneg_right cap sign))

set_option maxHeartbeats 1800000 in
theorem exact_three {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S)
    (rank : S.card=3) (floor : ∀p∈S,25000≤p) (mass : epsBound<∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S,25000≤z ∧ z≤500004191222 ∧ z∉core ∧ S=insert z core := by
  obtain ⟨sub,size,_⟩ := pieces pS qS
  obtain ⟨z,mz,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : core.card<S.card)
  have eqS : insert z core=S := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mz,sub⟩)
    (by rw [rank,card_insert_of_notMem fresh,size])
  refine ⟨z,mz,floor z mz,?_,fresh,eqS.symm⟩
  by_contra! big
  have rat : (500004191223:ℚ)≤z := by exact_mod_cast big
  have point : (1:ℚ)+5/(z:ℚ)≤1+5/500004191223 := add_le_add (le_refl _) 
    (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) (by norm_num : (0:ℚ)<500004191223) rat)
  have sign : 0≤∏z∈core,(1+5/(z:ℚ)) := prod_nonneg (fun _ _ => by positivity)
  rw [←eqS,prod_insert fresh] at mass
  have endp : (1+5/500004191223)*(∏z∈core,(1+5/(z:ℚ)))≤epsBound := by decide +kernel
  exact (not_lt_of_ge endp) (mass.trans_le (mul_le_mul_of_nonneg_right point sign))

end OMA.Large128.Refined19423

end

noncomputable section

/- Finite families of unitary-perfect numbers from the number of ordinary
dyadic successor runs. No bound on the repeated prime powers or on the
length of an individual run is assumed. The ordinary set consists of the
prime divisors greater than 3 whose exponent is one.

The main theorems are `finite_by_ordinary_breaks` and `exponent_iff_defects`
in `OMA.Large128.WholeRuns`. -/

noncomputable section

/- Positive odd prime powers and their ordered dyadic successor runs in
a unitary-perfect number. The run estimates and modular state argument
adapt the earlier 257 binary-component proof; the first modulus is now a
prime factor of a full component, and its size bound comes from the total
binary valuation of all successors. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem two_part_unique {k l u v : ℕ} (ou : Odd u) (ov : Odd v)
    (eq : 2^k*u=2^l*v) : k=l ∧ u=v := by
  obtain ⟨x,hx⟩ := ou
  obtain ⟨y,hy⟩ := ov
  have un : u≠0 := by omega
  have vn : v≠0 := by omega
  have fe := congrArg (fun t:ℕ => t.factorization 2) eq
  change (2^k*u).factorization 2=(2^l*v).factorization 2 at fe
  rw [Nat.factorization_mul (by positivity) un, Nat.factorization_mul (by positivity) vn,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ v by omega)] at fe
  have z : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

/-- The states along the path are the odd remainder and the current prime
modulo the first prime. All states are distinct. -/
theorem path_length {f D n : ℕ} {p b k : ℕ→ℕ}
    (first : f.Prime) (oddFirst : 2 < f) (firstD : f∣ p 0)
    (bounded : ∀ i ≤ n, Odd (b i) ∧ b i ≤ D)
    (past : ∀ i < n,2^(k i)*b i=D+b (i+1))
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (fresh : ∀ i, 0 < i → i ≤ n → ¬f ∣ p i) :
    n+1 ≤ (D+1)*f := by
  let : Fact f.Prime := ⟨first⟩
  have nonzero : (2 : ZMod f)≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 f).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have backward (i j : ℕ) (ni : i < n) (nj : j < n)
      (re : b (i+1)=b (j+1))
      (cong : (p (i+1) : ZMod f)=p (j+1)) :
      b i=b j ∧ (p i : ZMod f)=p j := by
    have same : 2^(k i)*b i=2^(k j)*b j := by rw [past i ni,past j nj,re]
    obtain ⟨ex,old⟩ := two_part_unique (bounded i ni.le).1 (bounded j nj.le).1 same
    have h1 : (2 : ZMod f)^(k i)*p i=p (i+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step i ni)
      simpa using lift
    have h2 : (2 : ZMod f)^(k j)*p j=p (j+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step j nj)
      simpa using lift
    refine ⟨old,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (k j) nonzero)
    rw [←ex,h1,cong,ex,←h2]
  have separate : ∀ i j,i ≤ j → j ≤ n → b i=b j →
      (p i : ZMod f)=p j → i=j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj _ hc
      by_contra ne
      have h0 : (p j : ZMod f)=0 := by rw [←hc]; exact (ZMod.natCast_eq_zero_iff _ _).mpr firstD
      exact fresh j (by omega) hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    | succ i ih =>
      intro j le hj hb hc
      obtain ⟨t,rfl⟩ : ∃t,j=t+1 := ⟨j-1,by omega⟩
      obtain ⟨be,pe⟩ := backward i t (by omega) (by omega) hb hc
      exact congrArg Nat.succ (ih t (by omega) (by omega) be pe)
  let state (i : Fin (n+1)) : Fin (D+1) × ZMod f :=
    (⟨b i,Nat.lt_succ_of_le (bounded i (by omega)).2⟩,p i)
  have one_to_one : Function.Injective state := by
    intro i j equal
    have hb := congrArg (fun u : Fin (D+1) × ZMod f => u.1.val) equal
    have hp := congrArg Prod.snd equal
    change b i=b j at hb
    change (p i : ZMod f)=p j at hp
    apply Fin.ext
    rcases le_total i.val j.val with le|le
    · exact separate i j le (by omega) hb hp
    · exact (separate j i le (by omega) hb.symm hp.symm).symm
  have count := Fintype.card_le_of_injective state one_to_one
  simpa using count



theorem bounded_path_length {K B n : ℕ} {p b k : ℕ→ℕ}
    (valid : ∀i≤ n,Odd (p i) ∧ 2< p i)
    (separate : ∀i,0< i → i≤ n → (p 0).Coprime (p i))
    (odd' : ∀i≤ n,Odd (b i)) (cap : ∀i≤ n,b i≤ B)
    (pos : ∀i< n,0< k i)
    (err : ∀i< n,2^(k i)*b i=K+b (i+1))
    (step : ∀i< n,2^(k i)*p i=p (i+1)+1) :
    n ≤ (K+1)*p 0+B := by
  classical
  have short (m : ℕ) (mn : m≤ n) (all : ∀i≤ m,b i≤ K) : m+1≤(K+1)*p 0 :=
    by
      let f := (p 0).minFac
      obtain ⟨odd,large⟩ := valid 0 (by omega)
      have fp := Nat.minFac_prime (by omega : p 0≠1)
      have fd : f∣ p 0 := Nat.minFac_dvd _
      have f2 : f≠2 := by
        intro hit
        have bad : 2∣ p 0 := hit ▸ fd
        obtain ⟨v,hv⟩ := odd
        omega
      have floor : 2< f := by have t : 2≤ f := fp.two_le; omega
      have stop := path_length fp floor fd (fun i hi => ⟨odd' i (by omega),all i hi⟩)
        (fun i hi => err i (by omega)) (fun i hi => step i (by omega))
        (fun i hi him fi => Nat.not_coprime_of_dvd_of_dvd fp.one_lt fd fi (separate i hi (by omega)))
      exact stop.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) fd))
  by_cases all : ∀i≤ n,b i≤ K
  · have := short n le_rfl all
    omega
  push Not at all
  let s := Nat.find all
  obtain ⟨sn,ex⟩ : s≤ n ∧ K< b s := Nat.find_spec all
  have start : s≤(K+1)*p 0 := by
    by_cases z : s=0
    · omega
    have old := short (s-1) (by omega) (fun i hi => by
      have no := Nat.find_min all (show i< s by omega)
      omega)
    omega
  have rise (i : ℕ) (hi : s+i≤ n) : b s+i≤ b (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have si : s+i< n := by omega
      have pw : 2≤(2:ℕ)^(k (s+i)) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (pos _ si)
      have mul := Nat.mul_le_mul_right (b (s+i)) pw
      have recurrence := err _ si
      rw [←Nat.add_assoc s i 1]
      omega
  have endcap := cap n le_rfl
  have total := rise (n-s) (by omega)
  rw [Nat.add_sub_of_le sn] at total
  omega

structure Run where
  n : ℕ
  p : ℕ → ℕ
  k : ℕ → ℕ
  mono : StrictMono p
  valid : ∀i≤ n,Odd (p i) ∧ 2< p i
  step : ∀i< n,2^(k i)*p i=p (i+1)+1

namespace Run

theorem kpos (r : Run) {i : ℕ} (hi : i< r.n) : 0< r.k i := by
  have grow := r.mono (Nat.lt_add_one i)
  have e := r.step i hi
  by_contra! z
  simp [show r.k i=0 by omega] at e
  omega

theorem two_le (r : Run) (i : ℕ) : 2≤ r.p i :=
  (Nat.le_of_lt (r.valid 0 (Nat.zero_le _)).2).trans (r.mono.monotone (Nat.zero_le i))

theorem doubled (r : Run) {i : ℕ} (hi : i< r.n) : 2*r.p i≤ r.p (i+1)+1 := by
  rw [←r.step i hi]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (r.kpos hi))

noncomputable def invPart (r : Run) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | t+1 => (r.p i : ℚ)/(r.p i+1) * invPart r (i+1) t

noncomputable def inv (r : Run) : ℚ := r.invPart 0 (r.n+1)

theorem inv_interval (r : Run) (i t : ℕ) :
    0< r.invPart i t ∧ r.invPart i t≤1 := by
  induction t generalizing i with
  | zero => simp [invPart]
  | succ t ih =>
    have ppos : (0:ℚ)< r.p i := by exact_mod_cast (show 0< r.p i by have := r.two_le i; omega)
    have qpos : (0:ℚ)< r.p i+1 := by positivity
    have z := ih (i+1)
    exact ⟨mul_pos (div_pos ppos qpos) z.1, (mul_le_mul_of_nonneg_left z.2
      (div_nonneg ppos.le qpos.le)).trans (by simpa using (div_le_one qpos).mpr (by linarith : (r.p i : ℚ)≤ r.p i+1))⟩

theorem inv_floor (r : Run) (i t : ℕ) (endp : i+t≤ r.n+1) :
    ((r.p i:ℚ)-1)/(r.p i+1) ≤ r.invPart i t := by
  have non (j : ℕ) : (0:ℚ)< r.p j := by
    have := r.two_le j
    exact_mod_cast (show 0< r.p j by omega)
  induction t generalizing i with
  | zero =>
    change _ ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith
  | succ t ih =>
    cases t with
    | zero =>
      simp only [invPart,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    | succ t =>
      have h := ih (i+1) (by omega)
      change _ ≤ (r.p i:ℚ)/(r.p i+1)*r.invPart (i+1) (t+1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      have edge : (2:ℚ)*r.p i≤ r.p (i+1)+1 := by exact_mod_cast r.doubled (show i< r.n by omega)
      have p1 : (0:ℚ)< r.p i+1 := by positivity
      have p2 : (0:ℚ)< r.p (i+1)+1 := by positivity
      rw [←mul_div_assoc]
      apply (le_div_iff₀ p2).mpr
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ p1.le
      nlinarith only [edge]

end Run


open Finset

namespace Run

theorem inv_split (r : Run) (s i t : ℕ) :
    r.invPart s (i+t)=r.invPart s i * r.invPart (s+i) t := by
  induction i generalizing s with
  | zero => simp [invPart]
  | succ i ih =>
    rw [Nat.succ_add,invPart,invPart,ih]
    have z : s+1+i=s+(i+1) := by omega
    rw [z,mul_assoc]

noncomputable def bits (r : Run) (i : ℕ) : ℕ := ∑t∈Finset.range i,r.k t

theorem inv_prefix (r : Run) (i : ℕ) (hi : i≤ r.n) :
    r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i))=r.p i := by
  induction i with
  | zero =>
    simp [invPart,bits,show (r.p 0:ℚ)+1≠0 by positivity]
  | succ i ih =>
    have old := ih (by omega)
    have e : (2:ℚ)^(r.k i)*r.p i=r.p (i+1)+1 := by exact_mod_cast r.step i (show i< r.n by omega)
    have b : r.bits (i+1)=r.bits i+r.k i := Finset.sum_range_succ _ _
    rw [r.inv_split 0 (i+1) 1,Nat.zero_add]
    rw [show r.invPart (i+1) 1=(r.p (i+1):ℚ)/(r.p (i+1)+1) by simp [invPart],b,pow_add]
    calc
      _ = (r.p (i+1)/(r.p (i+1)+1):ℚ)*
        ((2:ℚ)^(r.k i)*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))) := by ring
      _ = _ := by rw [old,e,div_mul_cancel₀ _ (by positivity)]

theorem defect (r : Run) (i t m : ℕ) (hm : m≤ r.p i) (endp : i+t≤ r.n+1) :
    1-r.invPart i t ≤ 2/((m:ℚ)+1) := by
  have fl := r.inv_floor i t endp
  have den : (0:ℚ)<(r.p i:ℚ)+1 := by positivity
  have dn : (0:ℚ)<(m:ℚ)+1 := by positivity
  have d : (m:ℚ)≤ r.p i := by exact_mod_cast hm
  have e : 1-((r.p i:ℚ)-1)/(r.p i+1)=2/((r.p i:ℚ)+1) := by field_simp; ring
  calc
    _ ≤ 1-((r.p i:ℚ)-1)/(r.p i+1) := sub_le_sub_left fl _
    _ = _ := e
    _ ≤ _ := (div_le_div_iff₀ den dn).mpr (by linarith)

end Run

noncomputable def invRuns : List Run → ℚ
  | [] => 1
  | r::rs => r.inv * invRuns rs

theorem invRuns_interval (rs : List Run) : 0 < invRuns rs ∧ invRuns rs≤1 := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have v := r.inv_interval 0 (r.n+1)
    exact ⟨mul_pos v.1 ih.1, (mul_le_mul_of_nonneg_left ih.2 v.1.le).trans (by simpa using v.2)⟩

/-- Uniform reciprocal deficit beyond an arbitrary cutoff for several
dyadic runs. The lengths of the individual runs may be arbitrarily large. -/
theorem runs_defect (rs : List Run) (m : ℕ) (floor : ∀r∈rs,m≤ r.p 0) :
    1-invRuns rs ≤ (2:ℚ)*rs.length/(m+1) := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have one := r.defect 0 (r.n+1) m (floor r (by simp)) (by omega)
    have rem := ih (fun t ht => floor t (by simp [ht]))
    have v := r.inv_interval 0 (r.n+1)
    have z := invRuns_interval rs
    change 1-r.inv≤ _ at one
    change _ ∧ r.inv≤1 at v
    have pair : 1-r.inv*invRuns rs ≤ (1-r.inv)+(1-invRuns rs) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr v.2) (sub_nonneg.mpr z.2)]
    calc
      _ ≤ (1-r.inv)+(1-invRuns rs) := pair
      _ ≤ _ := add_le_add one rem
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The first prime of a row at a large exponent is bounded in terms
of the fixed numerator and the number of successor runs. -/
theorem first_prime {K D a : ℕ} (r : Run) (rs : List Run)
    (Dp : 0< D) (big : 2*D<2^a) (floor : ∀s∈rs,r.p 0≤ s.p 0)
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p 0+1 ≤ 4*K*(rs.length+1) := by
  let t : ℚ := (2:ℚ)^a
  have tp : 0< t := by dsimp [t]; positivity
  have dp : (0:ℚ)< D := by exact_mod_cast Dp
  have lg : 2*(D:ℚ)< t := by dsimp [t]; exact_mod_cast big
  have pos : (0:ℚ)< K := by
    by_contra! z
    have inv := (invRuns_interval (r::rs)).1
    change t*K*invRuns (r::rs)=(t+1)*D at balance
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp.le z) inv.le,balance,
      mul_nonneg tp.le dp.le,dp]
  have v := (invRuns_interval (r::rs)).2
  change t*K*invRuns (r::rs)=(t+1)*D at balance
  have dk : D< K := by
    by_contra! z
    have zd : (K:ℚ)≤ D := by exact_mod_cast z
    nlinarith only [balance, mul_le_mul_of_nonneg_left v (mul_nonneg tp.le pos.le),
      mul_le_mul_of_nonneg_left zd tp.le,dp]
  have gap : (D:ℚ)+1≤ K := by exact_mod_cast dk
  have loss := runs_defect (r::rs) (r.p 0) (by simpa using floor)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at loss
  have pp : (0:ℚ)< r.p 0+1 := by positivity
  have bound := (le_div_iff₀ pp).mp loss
  have err : t≤2*(t*K*(1-invRuns (r::rs))) := by
    nlinarith only [balance,lg,mul_le_mul_of_nonneg_left gap tp.le]
  have bound' := mul_le_mul_of_nonneg_left bound (show 0≤2*(t*K) by positivity)
  have h : t*(r.p 0+1) ≤ t*(4*(K:ℚ)*(rs.length+1)) := by
    nlinarith only [bound',mul_le_mul_of_nonneg_right err pp.le]
  exact_mod_cast (le_of_mul_le_mul_left h tp)

open Finset

namespace Run

noncomputable def tailInv (r : Run) (rs : List Run) (i : ℕ) : ℚ :=
  r.invPart (i+1) (r.n-i)*invRuns rs

noncomputable def coeff (r : Run) (D i : ℕ) : ℕ := D*(r.p 0+1)*2^(r.bits i)

theorem prefix_balance {a K D : ℕ} (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (bal : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    (2:ℚ)^a*(K*r.p i:ℕ)*r.tailInv rs i=((2:ℚ)^a+1)*r.coeff D i := by
  have f : i+1+(r.n-i)=r.n+1 := by omega
  have s := r.inv_split 0 (i+1) (r.n-i)
  rw [f,Nat.zero_add] at s
  have e : invRuns (r::rs)=r.invPart 0 (i+1)*r.tailInv rs i := by
    change r.invPart 0 (r.n+1)*invRuns rs=_
    rw [s,mul_assoc]; rfl
  have pref := r.inv_prefix i hi
  push_cast
  calc
    _ = (2:ℚ)^a*K*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))*r.tailInv rs i := by rw [pref]; ring
    _ = ((2:ℚ)^a*K*invRuns (r::rs))*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)) := by rw [e]; ring
    _ = _ := by rw [bal]; simp only [coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem tail_bound (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (ordered : ∀q∈rs,r.p r.n≤ q.p 0) :
    r.tailInv rs i≤1 ∧ 1-r.tailInv rs i≤(2:ℚ)*(rs.length+1)/(r.p i+1) := by
  have h := r.inv_interval (i+1) (r.n-i)
  have v := invRuns_interval rs
  have low := r.defect (i+1) (r.n-i) (r.p i) (r.mono.monotone (by omega)) (by omega)
  have other := runs_defect rs (r.p i) (fun q hq => (r.mono.monotone hi).trans (ordered q hq))
  unfold tailInv
  refine ⟨(mul_le_mul_of_nonneg_left v.2 h.1.le).trans (by simpa using h.2),?_⟩
  have pair := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr v.2)
  calc
    _ ≤ (1-r.invPart (i+1) (r.n-i))+(1-invRuns rs) := by nlinarith only [pair]
    _ ≤ _ := add_le_add low other
    _ = _ := by ring

end Run

private theorem error_bound {p T C K H M : ℕ} {I : ℚ} (tp : 0< T) (cp : 0< C) (kp : 0< K)
    (size : p≤(T+1)*M) (small : I≤1) (defect : 1-I≤(H:ℚ)/(p+1))
    (bal : (T:ℚ)*(K*p:ℕ)*I=(T+1)*C) :
    C< K*p ∧ K*p-C≤ K*(M+H) := by
  have Tpos : (0:ℚ)< T := by exact_mod_cast tp
  have Cpos : (0:ℚ)< C := by exact_mod_cast cp
  have Kpos : (0:ℚ)< K := by exact_mod_cast kp
  have Pnon : (0:ℚ)≤ p := Nat.cast_nonneg _
  have Ppos : (0:ℚ)< p+1 := by positivity
  push_cast at bal
  have less : C< K*p := by
    have h := mul_le_mul_of_nonneg_left small (show 0≤(T:ℚ)*(K*p) by positivity)
    have v : (C:ℚ)< K*p := by
      by_contra! no
      nlinarith only [h,bal,mul_le_mul_of_nonneg_left no Tpos.le,Cpos]
    exact_mod_cast v
  have pbound : (p:ℚ)≤(T+1)*M := by exact_mod_cast size
  have loss := (le_div_iff₀ Ppos).mp defect
  have sh : (p:ℚ)*(1-I)≤ H := by nlinarith only [loss,small]
  have budget : (T+1:ℚ)*((K:ℚ)*p-C)≤(T+1)*(K*(M+H)) := by
    nlinarith only [bal,mul_le_mul_of_nonneg_left pbound Kpos.le,
      mul_le_mul_of_nonneg_left sh (mul_nonneg Tpos.le Kpos.le),mul_nonneg Kpos.le (Nat.cast_nonneg H : (0:ℚ)≤ H)]
  have final := le_of_mul_le_mul_left budget (by positivity)
  have ccast : ((K*p-C:ℕ):ℚ)=(K:ℚ)*p-C := by rw [Nat.cast_sub less.le,Nat.cast_mul]
  refine ⟨less,?_⟩
  exact_mod_cast (show ((K*p-C:ℕ):ℚ)≤ K*(M+H) by rw [ccast]; exact final)

noncomputable def maxRunPrime (z t : ℕ) : ℕ :=
  let B := z*(4*z*t+2*t)
  let m := 4*z*t
  (z+B)^((z+1)*m+B)*m

/-- One whole initial pure block is bounded, irrespective of the lengths
of every later block and of the exponents on its own dyadic edges. -/
theorem initial_run {a K D z : ℕ} (r : Run) (rs : List Run)
    (Ko : Odd K) (Dp : 0< D) (Kz : K≤ z) (big : 2*D<2^a)
    (ordered : ∀s∈rs,r.p r.n≤ s.p 0) (size : ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p r.n ≤ maxRunPrime z (rs.length+1) ∧
    r.coeff D r.n< K*r.p r.n := by
  let B := z*(4*z*(rs.length+1)+2*(rs.length+1))
  let m := 4*z*(rs.length+1)
  let b (i : ℕ) := K*r.p i-r.coeff D i
  have Kpos : 0< K := by obtain ⟨a,e⟩ := Ko; omega
  have zpos : 0< z := Kpos.trans_le Kz
  have first := first_prime r rs Dp big (fun s hs =>
    (r.mono.monotone (Nat.zero_le r.n)).trans (ordered s hs)) balance
  have start : r.p 0≤ m := by
    have plus := Nat.mul_le_mul_right (rs.length+1) (Nat.mul_le_mul_left 4 Kz)
    dsimp [m]; omega
  have get (i : ℕ) (hi : i≤ r.n) :
      r.coeff D i< K*r.p i ∧ b i≤ B := by
    have h := r.tail_bound rs i hi ordered
    have e := r.prefix_balance rs i hi balance
    have cpos : 0< r.coeff D i := by unfold Run.coeff; positivity
    have raw := error_bound (T:=2^a) (H:=2*(rs.length+1)) (by positivity) cpos Kpos
      ((size i hi).trans (Nat.mul_le_mul_left _ start)) h.1 (by simpa using h.2) (by simpa using e)
    exact ⟨raw.1,raw.2.trans (Nat.mul_le_mul_right _ Kz)⟩
  have res (i : ℕ) (hi : i≤ r.n) : r.coeff D i+b i=K*r.p i := by
    have := (get i hi).1
    dsimp [b]; omega
  have odd (i : ℕ) (hi : i≤ r.n) : Odd (b i) := by
    have op := (r.valid i hi).1
    have o0 := (r.valid 0 (by omega)).1
    have ev : Even (r.coeff D i) := ((o0.add_one.mul_left D).mul_right (2^(r.bits i)))
    have oh := Ko.mul op
    rw [←res i hi] at oh
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := oh
    exact ⟨b i/2,by omega⟩
  have next (i : ℕ) (hi : i< r.n) : 2^(r.k i)*b i=K+b (i+1) := by
    have cw : 2^(r.k i)*r.coeff D i=r.coeff D (i+1) := by
      unfold Run.coeff Run.bits
      rw [Finset.sum_range_succ,pow_add]
      ring
    have v := congrArg (fun q : ℕ => 2^(r.k i)*q) (res i hi.le)
    change 2^(r.k i)*(r.coeff D i+b i)=2^(r.k i)*(K*r.p i) at v
    rw [Nat.mul_add,cw,Nat.mul_left_comm, r.step i hi,Nat.mul_add,Nat.mul_one] at v
    have after := res (i+1) (by omega)
    omega
  have len := bounded_path_length r.valid separate odd (fun i hi => (get i hi).2)
    (fun _ hi => r.kpos hi) next r.step
  have len' : r.n≤(z+1)*m+B :=
    len.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega : K+1≤ z+1) start) _)
  have growth (i : ℕ) (hi : i< r.n) : r.p (i+1)≤(z+B)*r.p i := by
    have op : 0< b i := by obtain ⟨t,tv⟩ := odd i hi.le; omega
    have exp := Nat.le_mul_of_pos_right (2^(r.k i)) op
    rw [next i hi] at exp
    have cap := (get (i+1) (by omega)).2
    have size := Nat.mul_le_mul_right (r.p i) (show 2^(r.k i)≤ z+B by omega)
    rw [r.step i hi] at size
    omega
  have all (i : ℕ) (hi : i≤ r.n) : r.p i≤(z+B)^i*m := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      calc
        _ ≤ (z+B)*r.p i := growth i (by omega)
        _ ≤ (z+B)*((z+B)^i*m) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  refine ⟨(all _ le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by omega : 0< z+B) len')),(get _ le_rfl).1⟩

open Finset

noncomputable def Ordered : List Run → Prop
  | [] => True
  | r::rs => (∀q∈rs,r.p r.n< q.p 0) ∧ Ordered rs

noncomputable def horizon : ℕ → ℕ → ℕ
  | 0,z => 2*z
  | t+1,z => max (2*z) (horizon t (z*maxRunPrime z (t+1)))

theorem bound_runs (rs : List Run) {a K D z : ℕ}
    (odd : Odd K) (Dp : 0< D) (Dz : D≤ z) (Kz : K≤ z) (ord : Ordered rs)
    (size : ∀r∈rs,∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀r∈rs,∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (eq : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D) : 2^a≤ horizon rs.length z := by
  induction rs generalizing K D z with
  | nil =>
    simp only [invRuns,mul_one] at eq
    have raw : 2^a*K=(2^a+1)*D := by exact_mod_cast eq
    have dp : 0<2^a := by positivity
    have dk : D< K := by
      by_contra! le
      have up := Nat.mul_le_mul_left (2^a) le
      nlinarith only [raw,up,Dp]
    have gap := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt dk)
    change 2^a≤2*z
    nlinarith only [gap,raw,Dz,Nat.zero_le z]
  | cons r rs ih =>
    by_cases short : 2^a≤2*z
    · exact short.trans (le_max_left ..)
    have endOdd := (r.valid r.n le_rfl).1
    have init := initial_run r rs odd Dp Kz (by omega) (fun q hq => (ord.1 q hq).le)
      (size r (by simp)) (separate r (by simp)) eq
    have target := r.prefix_balance rs r.n le_rfl eq
    simp only [Run.tailInv,Nat.sub_self,Run.invPart,one_mul] at target
    have kb := Nat.mul_le_mul Kz init.1
    have next := ih (odd.mul endOdd) (show 0< r.coeff D r.n by unfold Run.coeff; positivity)
      (init.2.le.trans kb) kb ord.2 (fun q hq => size q (by simp [hq])) (fun q hq => separate q (by simp [hq])) target
    exact next.trans (le_max_right ..)

namespace Run

noncomputable def support (r : Run) : Finset ℕ := (Finset.range (r.n+1)).image r.p

theorem mem_support (r : Run) {q : ℕ} : q∈r.support ↔ ∃i≤ r.n,r.p i=q := by
  simp [support]

theorem support_valid (r : Run) {p : ℕ} (hp : p∈r.support) : Odd p ∧ 2< p := by
  obtain ⟨i,hi,rfl⟩ := r.mem_support.mp hp
  exact r.valid _ hi

noncomputable def entryInv (p : ℕ) : ℚ := (p:ℚ)/(p+1)

theorem invPart_product (r : Run) (s t : ℕ) :
    r.invPart s t=∏i∈Finset.range t,entryInv (r.p (s+i)) := by
  induction t generalizing s with
  | zero => simp [invPart]
  | succ t ih =>
    rw [Finset.prod_range_succ',invPart,ih]
    simp only [Nat.add_zero,entryInv]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have eq : s+1+i=s+(i+1) := by omega
    rw [eq]

theorem inv_support (r : Run) : r.inv=∏p∈r.support,entryInv p := by
  rw [support,Finset.prod_image r.mono.injective.injOn]
  simpa only [Run.inv,Nat.zero_add] using r.invPart_product 0 (r.n+1)

end Run

noncomputable def support : List Run → Finset ℕ
  | [] => ∅
  | r::rs => r.support∪support rs

theorem mem_runs {rs : List Run} {p : ℕ} : p∈support rs ↔ ∃r∈rs,p∈r.support := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih => simp [support,ih]

theorem inv_support (rs : List Run) (ord : Ordered rs) :
    invRuns rs=∏p∈support rs,Run.entryInv p := by
  induction rs with
  | nil => simp [invRuns,support]
  | cons r rs ih =>
    have dis : Disjoint r.support (support rs) := by
      apply Finset.disjoint_left.mpr
      intro p head tail
      obtain ⟨i,hi,rfl⟩ := r.mem_support.mp head
      obtain ⟨q,hq,hp⟩ := mem_runs.mp tail
      obtain ⟨j,_,e⟩ := q.mem_support.mp hp
      have x := r.mono.monotone hi
      have y := q.mono.monotone (Nat.zero_le j)
      have z := ord.1 q hq
      omega
    rw [support,Finset.prod_union dis,invRuns,r.inv_support,ih ord.2]



open Finset
open scoped Classical

noncomputable def Pure (p q : ℕ) : Prop := ∃k : ℕ,2^k*p=q+1

noncomputable def pureBreaks : List ℕ → ℕ
  | x::y::ys => (if Pure x y then 0 else 1)+pureBreaks (y::ys)
  | _ => 0

noncomputable def gaps : List ℕ → ℕ
  | x::y::ys => (if x∣ y+1 then 0 else 1)+gaps (y::ys)
  | _ => 0

namespace Run

noncomputable def single (x : ℕ) (h : Odd x ∧ 2< x) : Run where
  n := 0
  p i := x+i
  k _ := 0
  mono := fun _ _ lt => Nat.add_lt_add_left lt x
  valid := fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using h
  step := fun i hi => by omega

theorem single_support (x : ℕ) (h : Odd x ∧ 2< x) : (single x h).support={x} := by
  simp [single,support]

noncomputable def prepend (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : Run where
  n := r.n+1
  p := fun | 0 => x | i+1 => r.p i
  k := fun | 0 => k | i+1 => r.k i
  mono := strictMono_nat_of_lt_succ (fun | 0 => lt | i+1 => r.mono (Nat.lt_succ_self i))
  valid := fun | 0,_ => xp | i+1,h => r.valid i (by omega)
  step := fun | 0,_ => eq | i+1,h => r.step i (by omega)

theorem prepend_support (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : (r.prepend x k xp lt eq).support=insert x r.support := by
  ext q
  rw [mem_support,Finset.mem_insert,mem_support]
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact Or.inl he.symm
    | succ i => exact Or.inr ⟨i,Nat.le_of_succ_le_succ hi,he⟩
  · rintro (rfl|h)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i+1,Nat.succ_le_succ hi,he⟩

end Run

private theorem head_cover (x : ℕ) (xs : List ℕ)
    (sorted : (x::xs).Pairwise (·<·)) (prime : ∀p∈x::xs,Odd p ∧ 2< p) :
    ∃r : Run,∃rs : List Run,r.p 0=x ∧ Ordered (r::rs) ∧
      support (r::rs)=(x::xs).toFinset ∧ (r::rs).length≤1+pureBreaks (x::xs) := by
  classical
  induction xs generalizing x with
  | nil =>
    let r := Run.single x (prime x (by simp))
    refine ⟨r,[],rfl,⟨by simp,trivial⟩,?_,by simp [pureBreaks]⟩
    simp [support,r,Run.single_support]
  | cons y ys ih =>
    have ch := List.pairwise_cons.mp sorted
    have old := ih y ch.2 (fun p hp => prime p (List.mem_cons_of_mem x hp))
    obtain ⟨r,rs,e,ord,covered,count⟩ := old
    have xy := ch.1 y (by simp)
    have xlt : x< r.p 0 := e ▸ xy
    have xp := prime x (by simp)
    by_cases edge : Pure x y
    · obtain ⟨k,hk⟩ := edge
      have eq : 2^k*x=r.p 0+1 := by rw [e]; exact hk
      let v := r.prepend x k xp xlt eq
      refine ⟨v,rs,rfl,⟨ord.1,ord.2⟩,?_,?_⟩
      · change v.support∪support rs=_
        rw [show v.support=insert x r.support from r.prepend_support .., Finset.insert_union]
        change insert x (support (r::rs))=_
        simp only [covered,List.toFinset_cons]
      · simpa only [List.length_cons,pureBreaks,if_pos (show Pure x y from ⟨k,hk⟩),Nat.zero_add] using count
    · let v := Run.single x xp
      refine ⟨v,r::rs,rfl,⟨?_,ord⟩,?_,?_⟩
      · intro q hq
        change x< q.p 0
        rcases List.mem_cons.mp hq with rfl|inRest
        · exact xlt
        · exact (xlt.trans_le (r.mono.monotone (Nat.zero_le r.n))).trans (ord.1 q inRest)
      · change v.support∪support (r::rs)=_
        simp only [show v.support={x} from Run.single_support ..,covered,List.toFinset_cons,Finset.singleton_union]
      · simp only [pureBreaks,if_neg edge,List.length_cons] at count ⊢
        omega

/-- Maximal successive dyadic runs give a cover with at most one more
block than there are non-dyadic consecutive pairs. -/
theorem sorted_cover (U : Finset ℕ) (prime : ∀p∈U,Odd p ∧ 2< p) :
    ∃rs : List Run,Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks (U.sort (·≤·)) := by
  classical
  let l := U.sort (·≤·)
  have mems : l.toFinset=U := Finset.sort_toFinset _ _
  have sorted : l.Pairwise (·<·) := U.sortedLT_sort.pairwise
  have pr (p : ℕ) (hp : p∈l) := prime p (mems ▸ List.mem_toFinset.mpr hp)
  change ∃rs : List Run, Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks l
  cases he : l with
  | nil =>
    have set : U=∅ := by rw [←mems,he]; rfl
    exact ⟨[],trivial,set.symm,by simp [pureBreaks]⟩
  | cons x xs =>
    obtain ⟨r,rs,_,ord,cov,card⟩ := head_cover x xs (he ▸ sorted) (he ▸ pr)
    exact ⟨r::rs,ord,cov.trans (he ▸ mems),card⟩



end OMA.Large128.WholeRuns

end

noncomputable section

/- The normalization by the simple prime 3 bounds the total binary
divisibility of all successor edges of all prime-power components. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem relative_size {a K D : ℕ} {U : Finset ℕ} (r : Run) (sub : r.support⊆U)
    (odd : Odd K) (valid : ∀p∈U,Odd p)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) :
    ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0 := by
  have totalOdd : Odd (K*(∏p∈U,p)) := odd.mul
    (prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) odd_one valid)
  have twoPrime : Nat.Coprime 2 (K*(∏p∈U,p)) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => by obtain ⟨k,hk⟩ := totalOdd; omega)
  have grows (i : ℕ) (hi : i≤ r.n) : r.p i≤2^(r.bits i)*r.p 0 := by
    induction i with
    | zero => simp [Run.bits]
    | succ i ih =>
      have old := ih (by omega)
      have edge := r.step i (by omega : i< r.n)
      have up := Nat.mul_le_mul_left (2^(r.k i)) old
      rw [edge] at up
      have extra : r.bits (i+1)=r.bits i+r.k i := sum_range_succ _ _
      rw [extra,pow_add]
      exact (Nat.le_succ _).trans (up.trans_eq (by ring))
  intro i hi
  let V := (range i).image fun j => r.p (j+1)
  have inc : V⊆U := by
    intro x hv
    obtain ⟨j,jv,rfl⟩ := mem_image.mp hv
    exact sub (r.mem_support.mpr ⟨j+1,by have := mem_range.mp jv; omega,rfl⟩)
  have dv : 2^(r.bits i)∣∏p∈V,(p+1) := by
    dsimp only [V]
    rw [prod_image (f:=fun p : ℕ => p+1) (by
      intro j _ k _ eq
      have h := r.mono.injective eq
      omega)]
    rw [Run.bits,←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro j hj
    have e := r.step j (by have := mem_range.mp hj; omega : j< r.n)
    exact ⟨r.p j,e.symm⟩
  have all := dv.trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) inc)
  have total : 2^(r.bits i)∣2^a*(K*(∏p∈U,p)) := by
    rw [←Nat.mul_assoc,←eq]
    exact all.trans (dvd_mul_left _ _)
  have exp := (twoPrime.pow_left _).dvd_of_dvd_mul_right total
  have cap := Nat.le_of_dvd (by positivity : 0<2^a) exp
  exact (grows i hi).trans (Nat.mul_le_mul_right _ (by omega))

noncomputable def runHorizon (K D g : ℕ) :=
  (range (g+2)).sup fun j => (horizon j (max K D)).log2

/-- This bound is independent of the sizes of the coprime odd input values
and of the lengths of individual adjacency runs. -/
theorem full_component_bound {a K D g : ℕ} {U : Finset ℕ} (odd : Odd K) (dp : 0< D)
    (valid : ∀p∈U,Odd p ∧ 2< p) (cop : (U:Set ℕ).Pairwise Nat.Coprime)
    (few : pureBreaks (U.sort (·≤·))≤ g)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) : a≤ runHorizon K D g := by
  obtain ⟨rs,ord,cover,card⟩ := sorted_cover U valid
  have incl (r : Run) (hr : r∈rs) : r.support⊆U := fun p hp => cover ▸ mem_runs.mpr ⟨r,hr,hp⟩
  have inv : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D := by
    rw [inv_support rs ord,cover]
    have cast := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at cast
    have nz : (∏p∈U,((p:ℚ)+1))≠0 := (prod_pos (fun _ _ => by positivity)).ne'
    simp only [Run.entryInv,prod_div_distrib]
    rw [←mul_div_assoc,div_eq_iff nz]
    exact cast.symm
  have bounded := bound_runs rs odd dp (le_max_right K D) (le_max_left K D) ord
    (fun r hr => relative_size r (incl r hr) odd (fun p hp => (valid p hp).1) eq) (by
      intro r hr i ip hi
      apply cop (incl r hr (r.mem_support.mpr ⟨0,Nat.zero_le _,rfl⟩))
        (incl r hr (r.mem_support.mpr ⟨i,hi,rfl⟩))
      exact (r.mono ip).ne) inv
  have log := (Nat.le_log2 (by have p:=pow_pos (by decide : 0<(2:ℕ)) a; omega)).mpr bounded
  exact log.trans (le_sup (f:=fun j => (horizon j (max K D)).log2) (mem_range.mpr (by omega)))

end OMA.Large128.WholeRuns

end

noncomputable section

/- The normalized successor identity for complete odd prime-power values
of a unitary-perfect number in which 3 occurs simply. -/
namespace OMA.Large128.WholeRuns
open Finset

noncomputable def bases (n : ℕ) := (n.primeFactors.erase 2).erase 3

noncomputable def blocks (n : ℕ) := (bases n).image fun p => p^n.factorization p

private theorem base_facts {n p : ℕ} (np : 0< n) (hp : p∈bases n) :
    p.Prime ∧ 2< p ∧ 0< n.factorization p ∧ Odd (p^n.factorization p) ∧ 2< p^n.factorization p := by
  obtain ⟨_,h2⟩ := mem_erase.mp hp
  obtain ⟨p2,pm⟩ := mem_erase.mp h2
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp pm
  have low := pp.two_le
  have ep := pp.factorization_pos_of_dvd np.ne' pn
  have pw := Nat.pow_le_pow_right (by omega : 0< p) (by omega : 1≤ n.factorization p)
  rw [pow_one] at pw
  exact ⟨pp,by omega,ep,(pp.odd_of_ne_two p2).pow,by omega⟩

private theorem powered_coprime {n p q : ℕ} (np : 0< n) (hp : p∈bases n) (hq : q∈bases n)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (base_facts np hp).1 (base_facts np hq).1).mpr ne).pow_left _).pow_right _

theorem block_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) :
    (∀w∈blocks n,Odd w ∧ 2< w) ∧ ((blocks n):Set ℕ).Pairwise Nat.Coprime ∧
    (2^(padicValNat 2 n)+1)*2*(∏w∈blocks n,(w+1))=
      2^(padicValNat 2 n)*3*(∏w∈blocks n,w) := by
  have valid (w : ℕ) (hw : w∈blocks n) : Odd w ∧ 2< w := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact (base_facts h.2 hp).2.2.2
  have pair : ((blocks n):Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact powered_coprime h.2 hp hq (fun eq => ne (eq ▸ rfl))
  have inj : Set.InjOn (fun p => p^n.factorization p) (bases n) := by
    intro p hp q hq equal
    by_contra ne
    change p^n.factorization p=q^n.factorization q at equal
    have cop := powered_coprime h.2 hp hq ne
    rw [equal,Nat.coprime_self] at cop
    have size := (base_facts h.2 hq).2.2.2.2
    omega
  have twoM := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,h.2.ne'⟩
  have threeM : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,h.2.ne'⟩⟩
  have extract (f : ℕ→ℕ) : ∏p∈n.primeFactors,f p=f 2*(f 3*∏p∈bases n,f p) := by
    rw [←mul_prod_erase n.primeFactors f twoM,←mul_prod_erase (n.primeFactors.erase 2) f threeM]
    rfl
  have pos := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [extract (fun p => p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at pos
  rw [extract (fun p => 1+p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at bal
  have balanced := bal.trans (congrArg (fun t : ℕ => 2*t) pos.symm)
  refine ⟨valid,pair,?_⟩
  simp only [blocks,prod_image inj]
  simp only [Nat.add_comm 1] at balanced
  nlinarith only [balanced]

theorem physical_full_breaks {n g : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) (few : pureBreaks ((blocks n).sort (·≤·))≤ g) :
    padicValNat 2 n ≤ runHorizon 3 2 g := by
  obtain ⟨valid,cop,eq⟩ := block_data h two three simple
  exact full_component_bound (by decide) (by decide) valid cop few eq

end OMA.Large128.WholeRuns

end

noncomputable section

/- At bounded repeated-prime count the unitary-perfect numbers with a
bounded number of breaks between ordinary dyadic successors form a finite
set. The repeated primes and their exponents can vary freely. -/
namespace OMA.Large128.WholeRuns
open Finset
open scoped Classical

private noncomputable def edgeCost : Option ℕ → ℕ → ℕ
  | none,_ => 0
  | some x,y => if Pure x y then 0 else 1

private noncomputable def scan (p : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => edgeCost p x+scan (some x) xs

private theorem scan_cons (p : ℕ) (l : List ℕ) : scan (some p) l=pureBreaks (p::l) := by
  induction l generalizing p with
  | nil => simp [scan,pureBreaks]
  | cons x xs ih => simp only [scan,edgeCost,ih,pureBreaks]

private theorem scan_nil (l : List ℕ) : scan none l=pureBreaks l := by
  cases l with
  | nil => simp [scan,pureBreaks]
  | cons x xs => simp only [scan,edgeCost,Nat.zero_add,scan_cons]

private theorem cost_le (p : Option ℕ) (x : ℕ) : edgeCost p x≤1 := by
  cases p with
  | none => simp [edgeCost]
  | some p => simp only [edgeCost]; split <;> omega

private theorem scan_change (p q : Option ℕ) (l : List ℕ) : scan p l≤ scan q l+1 := by
  cases l with
  | nil => simp [scan]
  | cons x xs => simp only [scan]; have := cost_le p x; omega

theorem filter_breaks (f : ℕ→Bool) (l : List ℕ) :
    pureBreaks l≤ pureBreaks (l.filter f)+2*(l.filter fun x => !(f x)).length := by
  have scanBound (p : Option ℕ) : scan p l≤ scan p (l.filter f)+2*(l.filter fun x => !(f x)).length := by
    induction l generalizing p with
    | nil => simp [scan]
    | cons x xs ih =>
      cases t : f x with
      | true => simp only [List.filter_cons,t,Bool.not_true,if_true,Bool.false_eq_true,if_false,scan]
                have := ih (some x)
                omega
      | false => simp only [List.filter_cons,t,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,scan]
                 have rest := ih (some x)
                 have start := scan_change (some x) p (xs.filter f)
                 have add := cost_le p x
                 omega
  simpa only [scan_nil] using scanBound none

noncomputable def ordinaryList (n : ℕ) := ((blocks n).sort (·≤·)).filter fun p => decide p.Prime

theorem ordinary_mem {n p : ℕ} (np : 0< n) :
    p∈ordinaryList n ↔ p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣ n ∧ n.factorization p=1 := by
  constructor
  · intro m
    obtain ⟨ls,test⟩ := List.mem_filter.mp m
    have pp : p.Prime := of_decide_eq_true test
    have inc := ((blocks n).mem_sort (·≤·)).mp ls
    obtain ⟨b,hb,eq⟩ := mem_image.mp inc
    have exp : n.factorization b=1 := by
      by_contra bad
      exact (Nat.Prime.not_prime_pow' bad) (eq ▸ pp)
    rw [exp,pow_one] at eq
    subst b
    obtain ⟨n3,mem⟩ := mem_erase.mp hb
    obtain ⟨n2,prime⟩ := mem_erase.mp mem
    exact ⟨pp,n2,n3,Nat.dvd_of_mem_primeFactors prime,exp⟩
  · rintro ⟨pr,p2,p3,dv,exp⟩
    apply List.mem_filter.mpr
    refine ⟨((blocks n).mem_sort (·≤·)).mpr (mem_image.mpr ⟨p,?_,by simp [exp]⟩),decide_eq_true pr⟩
    exact mem_erase.mpr ⟨p3,mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,dv,np.ne'⟩⟩⟩

theorem break_bound {n : ℕ} {S : Finset ℕ} (np : 0< n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    pureBreaks ((blocks n).sort (·≤·))≤ pureBreaks (ordinaryList n)+2*S.card := by
  let l := (blocks n).sort (·≤·)
  let bad := l.filter fun x => !(decide x.Prime)
  have inc : bad.toFinset⊆S.image (fun p => p^n.factorization p) := by
    intro x hx
    obtain ⟨hm,abs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (((blocks n).mem_sort (·≤·)).mp hm)
    obtain ⟨_,mem⟩ := mem_erase.mp hp
    obtain ⟨p2,m⟩ := mem_erase.mp mem
    obtain ⟨pr,pn,_⟩ := Nat.mem_primeFactors.mp m
    have ep := pr.factorization_pos_of_dvd np.ne' pn
    have ne : n.factorization p≠1 := by
      intro eq
      simp [eq,pr] at abs
    refine mem_image.mpr ⟨p,(hs p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization np.ne').mpr (by omega)⟩,rfl⟩
  have cnt := (card_le_card inc).trans card_image_le
  have nd : bad.Nodup := (Finset.sort_nodup _ _).filter _
  rw [List.toFinset_card_of_nodup nd] at cnt
  have old := filter_breaks (fun x => decide x.Prime) l
  change pureBreaks l≤ pureBreaks (ordinaryList n)+2*bad.length at old
  exact old.trans (by omega)

theorem exponent_by_ordinary_breaks {n m g : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (kernelCap : S.card≤ m)
    (chainCap : pureBreaks (ordinaryList n)≤ g) : padicValNat 2 n≤ runHorizon 3 2 (g+2*m) :=
  physical_full_breaks h two three simple ((break_bound h.2 hs).trans (by omega))

theorem finite_by_ordinary_breaks (m g : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
      (∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) ∧
      pureBreaks (ordinaryList n)≤ g}.Finite := by
  let W := ⋃c∈Set.Iic (runHorizon 3 2 (g+2*m)+2),{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=c}
  have fin : W.Finite := (Set.finite_Iic _).biUnion fun c _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors c
  apply fin.subset
  rintro n ⟨h,two,three,simple,⟨S,hs,cap⟩,chain⟩
  have exp := exponent_by_ordinary_breaks h two three simple hs cap chain
  have card := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le h
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨h,rfl⟩

end OMA.Large128.WholeRuns

end

noncomputable section

/- A computable gap count and an equivalent bound for any family in
the 16381 branch or with the same bounded repeated-prime count. -/
namespace OMA.Large128.WholeRuns
open Finset

noncomputable def oddPredecessor (q : ℕ) := (q+1)/2^(padicValNat 2 (q+1))

theorem pure_iff_predecessor {p q : ℕ} (odd : Odd p) : Pure p q ↔ p=oddPredecessor q := by
  have ny := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  change ¬2∣(q+1)/2^((q+1).factorization 2) at ny
  have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have ov : Odd (oddPredecessor q) := by
    unfold oddPredecessor
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.odd_iff.mpr (by omega)
  have de : 2^(padicValNat 2 (q+1))*oddPredecessor q=q+1 := by
    simpa only [oddPredecessor,Nat.factorization_def _ Nat.prime_two] using eq
  constructor
  · rintro ⟨k,hk⟩
    exact (two_part_unique odd ov (hk.trans de.symm)).2
  · rintro rfl
    exact ⟨_,de⟩

noncomputable def defects (n : ℕ) :=
  let l:=ordinaryList n
  ((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length

private theorem breaks_zip (l : List ℕ) (odd : ∀p∈l,Odd p) :
    pureBreaks l=((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length := by
  classical
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _=(if Pure x y then 0 else 1)+pureBreaks (y::ys) := rfl
      _=_ := by
        rw [breaks_zip (y::ys) (fun p hp => odd p (List.mem_cons_of_mem x hp)),pure_iff_predecessor (odd x (by simp))]
        by_cases hit : x=oddPredecessor y <;> simp [hit,Nat.add_comm]

theorem defects_eq {n : ℕ} (pos : 0< n) : defects n=pureBreaks (ordinaryList n) :=
  (breaks_zip _ fun p hp => by
    obtain ⟨pp,nt,_⟩ := (ordinary_mem pos).mp hp
    exact pp.odd_of_ne_two nt).symm

private theorem breaks_le_length (l : List ℕ) : pureBreaks l≤ l.length := by
  match l with
  | [] => decide
  | [x] => change 0≤1; decide
  | x::y::ys =>
    have h := breaks_le_length (y::ys)
    simp only [pureBreaks,List.length_cons] at h ⊢
    split <;> omega

theorem defects_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : defects n≤ padicValNat 2 n+1 := by
  rw [defects_eq h.2]
  have l := breaks_le_length (ordinaryList n)
  have nodup : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have sub : (ordinaryList n).toFinset⊆n.primeFactors.filter (fun p => p≠2) := by
    intro p hp
    obtain ⟨pp,p2,_,pn,_⟩ := (ordinary_mem h.2).mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩,p2⟩
  have bound := (card_le_card sub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h)
  rw [List.toFinset_card_of_nodup nodup] at bound
  exact l.trans bound

theorem exponent_iff_defects {m : ℕ} (R : ℕ→Prop) (data : ∀n,R n →
    Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
    ∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) :
    (∃A : ℕ,∀n,R n → padicValNat 2 n≤ A) ↔ (∃g : ℕ,∀n,R n → defects n≤ g) := by
  constructor
  · rintro ⟨A,bound⟩
    exact ⟨A+1,fun n hn => (defects_le (data n hn).1).trans (Nat.add_le_add_right (bound n hn) _)⟩
  · rintro ⟨g,cap⟩
    refine ⟨runHorizon 3 2 (g+2*m),?_⟩
    intro n hn
    obtain ⟨h,two,three,simple,S,hs,lim⟩ := data n hn
    exact exponent_by_ordinary_breaks h two three simple hs lim ((defects_eq h.2) ▸ cap n hn)

end OMA.Large128.WholeRuns

end

end

noncomputable section

/- Direct public expression for consecutive ordinary dyadic successors. -/
namespace OMA.Large128.WholeRuns
open Finset

noncomputable def publicList (n : ℕ) :=
  (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)

theorem list_eq_public {n : ℕ} (np : 0<n) : ordinaryList n=publicList n := by
  have ls : (ordinaryList n).Pairwise (·≤·) :=
    ((blocks n).pairwise_sort (·≤·)).filter _
  have rs : (publicList n).Pairwise (·≤·) := Finset.pairwise_sort _ _
  have ln : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have rn : (publicList n).Nodup := Finset.sort_nodup _ _
  apply List.Perm.eq_of_pairwise' ls rs
  apply List.perm_ext_iff_of_nodup ln rn |>.mpr
  intro p
  rw [ordinary_mem np]
  simp only [publicList,Finset.mem_sort,mem_filter,mem_erase,Nat.mem_primeFactors]
  have nz := np.ne'
  tauto

theorem count_public {n : ℕ} (np : 0<n) :
    let l:=publicList n
    ((l.zip l.tail).filter fun t => decide (t.1≠(t.2+1)/2^(padicValNat 2 (t.2+1)))).length=defects n := by
  dsimp only
  rw [←list_eq_public np]
  rfl

end OMA.Large128.WholeRuns

end

noncomputable section

/- Failure of pure adjacency can be charged either to a missing ordinary
divisibility or to a successor involving a repeated prime. -/
namespace OMA.Large128.WholeRuns
open Finset OMA.ElevenIndexPairs
open scoped Classical

noncomputable def ordinary (n : ℕ) : Finset ℕ := (ordinaryList n).toFinset

noncomputable def charged (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (ordinary n).filter fun p => (S.filter fun z => z∣ p+1).Nonempty

private noncomputable def receipts (T : Finset ℕ) (y : ℕ) := T.filter fun q => q∣ y+1

private theorem ordinary_facts {n p : ℕ} (np : 0< n) (hp : p∈ordinary n) :
    p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣ n ∧ n.factorization p=1 :=
  (ordinary_mem np).mp (List.mem_toFinset.mp hp)

private theorem simple_facts {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∣ n) (simple : n.factorization 3=1) (hp : p∈insert 3 (ordinary n)) :
    p.Prime ∧ p≠2 ∧ p∣ n ∧ n.factorization p=1 := by
  rcases mem_insert.mp hp with rfl|mem
  · exact ⟨Nat.prime_three,by decide,three,simple⟩
  · obtain ⟨pr,p2,_,div,e⟩ := ordinary_facts h.2 mem
    exact ⟨pr,p2,div,e⟩

private theorem receipt_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∣ n) (simple : n.factorization 3=1) :
    (∑y∈ordinary n,(receipts (insert 3 (ordinary n)) y).card)≤(ordinary n).card+1 := by
  let T:=insert 3 (ordinary n)
  let A:=receipts T
  have disjoint : ((ordinary n):Set ℕ).PairwiseDisjoint A := by
    intro y hy z hz ne
    apply disjoint_left.mpr
    intro p py pz
    obtain ⟨tf,dy⟩ := mem_filter.mp py
    obtain ⟨_,dz⟩ := mem_filter.mp pz
    obtain ⟨pp,p2,_,e⟩ := simple_facts h three simple tf
    obtain ⟨yp,_,_,yn,ey⟩ := ordinary_facts h.2 hy
    obtain ⟨zp,_,_,zn,ez⟩ := ordinary_facts h.2 hz
    have sq := collision h yp yn zp zn ne pp p2 (by simpa only [ey,pow_one,Nat.add_comm] using dy)
      (by simpa only [ez,pow_one,Nat.add_comm] using dz)
    have val := (pp.pow_dvd_iff_le_factorization h.2.ne').mp sq
    omega
  have sub : (ordinary n).biUnion A⊆T := by
    intro p hp
    obtain ⟨y,_,py⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp py).1
  have cap := (card_le_card sub).trans (card_insert_le _ _)
  rwa [card_biUnion disjoint] at cap

private theorem side_prime {n x y : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n)
    (xm : x∈ordinary n) (ym : y∈ordinary n) (edge : x∣ y+1) (im : ¬Pure x y)
    (unpaid : y∉charged n S) :
    ∃q∈insert 3 (ordinary n),q≠x ∧ q∣ y+1 := by
  obtain ⟨w,eq⟩ := edge
  have wpos : 0< w := by by_contra! no; simp [show w=0 by omega] at eq
  have other : ∃q : ℕ,q.Prime ∧ q≠2 ∧ q∣ w := by
    by_contra! empty
    have power := Nat.eq_prime_pow_of_unique_prime_dvd wpos.ne' fun {p} hp pd => by
      by_contra ne
      exact empty p hp ne pd
    exact im ⟨w.primeFactorsList.length,(congrArg (fun t : ℕ => t*x) power.symm).trans
      ((Nat.mul_comm w x).trans eq.symm)⟩
  obtain ⟨q,qp,q2,qw⟩ := other
  have qy : q∣ y+1 := eq ▸ (qw.trans (dvd_mul_left w x))
  obtain ⟨xp,x2,_,_,ex⟩ := ordinary_facts h.2 xm
  obtain ⟨yp,_,_,yn,ey⟩ := ordinary_facts h.2 ym
  have qn := component h yp yn qp q2 (by simpa only [ey,pow_one,Nat.add_comm] using qy)
  have out : q∉S := fun member => unpaid (mem_filter.mpr ⟨ym,q,mem_filter.mpr ⟨member,qy⟩⟩)
  have pos := qp.factorization_pos_of_dvd h.2.ne' qn
  have no : ¬2≤ n.factorization q := fun big => out ((hs q).mpr
    ⟨qp,q2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
  have mem : q∈insert 3 (ordinary n) := by
    by_cases qt : q=3
    · exact mem_insert.mpr (Or.inl qt)
    · exact mem_insert_of_mem (List.mem_toFinset.mpr ((ordinary_mem h.2).mpr ⟨qp,q2,qt,qn,by omega⟩))
  refine ⟨q,mem,?_,qy⟩
  intro same
  subst q
  have square : x^2∣ y+1 := eq ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left x qw)
  have product : y+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    have factor := dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨yp,yn,h.2.ne'⟩)
    simpa only [ey,pow_one,Nat.add_comm 1 y] using factor
  have relatively := (Nat.prime_two.coprime_iff_not_dvd.mpr fun dv =>
    x2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two xp).mp dv).symm).symm
  have magnitude := (xp.pow_dvd_iff_le_factorization h.2.ne').mp
    ((relatively.pow_left 2).dvd_of_dvd_mul_left (square.trans product))
  omega

private theorem row_charge {n x y : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n)
    (xm : x∈ordinary n) (ym : y∈ordinary n) (edge : x∣ y+1) :
    1+(if Pure x y then 0 else 1)≤
      (receipts (insert 3 (ordinary n)) y).card+(if y∈charged n S then 1 else 0) := by
  have one : x∈receipts (insert 3 (ordinary n)) y := mem_filter.mpr ⟨mem_insert_of_mem xm,edge⟩
  have lb := card_pos.mpr ⟨x,one⟩
  by_cases pure : Pure x y
  · simp only [if_pos pure]; omega
  · simp only [if_neg pure]
    by_cases paid : y∈charged n S
    · simp only [if_pos paid]; omega
    · simp only [if_neg paid,Nat.add_zero]
      obtain ⟨q,hq,ne,dv⟩ := side_prime h hs xm ym edge pure paid
      have second : q∈receipts (insert 3 (ordinary n)) y := mem_filter.mpr ⟨hq,dv⟩
      exact one_lt_card.mpr ⟨q,second,x,one,ne⟩

private theorem ledger (n : ℕ) (S : Finset ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (x : ℕ) (xs : List ℕ)
    (inside : ∀p∈x::xs,p∈ordinary n) :
    xs.length+pureBreaks (x::xs)≤
      (xs.map fun y => (receipts (insert 3 (ordinary n)) y).card).sum+
      (xs.map fun y => if y∈charged n S then 1 else 0).sum+2*gaps (x::xs) := by
  induction xs generalizing x with
  | nil => simp [pureBreaks,gaps]
  | cons y ys ih =>
    have tail := ih y fun p hp => inside p (List.mem_cons_of_mem x hp)
    simp only [List.length_cons,List.map_cons,List.sum_cons,pureBreaks,gaps]
    by_cases edge : x∣ y+1
    · have step := row_charge h hs (inside x (by simp)) (inside y (by simp)) edge
      simp only [if_pos edge,Nat.zero_add]
      omega
    · simp only [if_neg edge]
      split <;> omega

/-- Multiple copies of a repeated prime in a successor cost just one hit. -/
theorem pure_breaks_by_charged_gaps {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    defects n ≤ 2*gaps (ordinaryList n)+(charged n S).card+2 := by
  rw [defects_eq h.2]
  let l:=ordinaryList n
  let U:=ordinary n
  let C:=charged n S
  let charge := fun y => (receipts (insert 3 U) y).card
  let mark := fun y => if y∈C then 1 else 0
  have nd : l.Nodup := (Finset.sort_nodup _ _).filter _
  have all : l.toFinset=U := rfl
  have c : (l.map charge).sum≤ U.card+1 := by
    rw [←List.sum_toFinset charge nd,all]
    exact receipt_budget h three simple
  have count : U.card=l.length := all ▸ List.toFinset_card_of_nodup nd
  have filtered : U.filter (fun y => y∈C)=C := by
    ext p
    change p∈(ordinary n).filter (fun y => y∈charged n S) ↔ p∈charged n S
    exact ⟨fun hit => (mem_filter.mp hit).2,fun hit => mem_filter.mpr ⟨(mem_filter.mp hit).1,hit⟩⟩
  have hits : (l.map mark).sum=C.card := by
    rw [←List.sum_toFinset mark nd,all]
    simpa only [mark,Finset.sum_boole,Nat.cast_id] using congrArg (fun k : Finset ℕ => k.card) filtered
  change pureBreaks l≤2*gaps l+C.card+2
  cases list : l with
  | nil => simp [pureBreaks,gaps]
  | cons x xs =>
    have inc (p : ℕ) (hp : p∈x::xs) : p∈ordinary n := by
      apply List.mem_toFinset.mpr
      change p∈l
      rw [list]
      exact hp
    have step := ledger n S h hs x xs inc
    change xs.length+pureBreaks (x::xs)≤(xs.map charge).sum+(xs.map mark).sum+2*gaps (x::xs) at step
    simp only [list,List.map_cons,List.sum_cons,List.length_cons] at c count hits
    omega

theorem exponent_by_charged_gaps {n m g k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n) (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (size : S.card≤ m)
    (missing : gaps (ordinaryList n)≤ g) (hits : (charged n S).card≤ k) :
    padicValNat 2 n≤ runHorizon 3 2 (2*g+k+2+2*m) := by
  have bound := pure_breaks_by_charged_gaps h three simple hs
  rw [defects_eq h.2] at bound
  exact exponent_by_ordinary_breaks h two three simple hs size (by omega)

end OMA.Large128.WholeRuns

end

noncomputable section

/- Separate the distinct ordinary successors supplied by the repeated primes
into exclusive and shared suppliers. -/
namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass OMA.Large128.WholeRuns

noncomputable def touched (T S : Finset ℕ) := T.filter fun p => (S.filter fun u => u∣ p+1).Nonempty

noncomputable def shared (T S : Finset ℕ) :=
  T.filter fun p => ((T.erase p).filter fun q => (S.filter fun u => u∣ p+1 ∧ u∣ q+1).Nonempty).Nonempty

theorem mem_shared {T S : Finset ℕ} {p : ℕ} : p∈shared T S ↔
    p∈T ∧ ∃q∈T,q≠p ∧ ∃u∈S,u∣ p+1 ∧ u∣ q+1 := by
  constructor
  · intro m
    obtain ⟨pm,q,qm⟩ := mem_filter.mp m
    obtain ⟨qT,u,um⟩ := mem_filter.mp qm
    obtain ⟨qu,dp,dq⟩ := mem_filter.mp um
    exact ⟨pm,q,(mem_erase.mp qT).2,(mem_erase.mp qT).1,u,qu,dp,dq⟩
  · rintro ⟨pm,q,qT,ne,u,um,dp,dq⟩
    exact mem_filter.mpr ⟨pm,q,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,qT⟩,u,mem_filter.mpr ⟨um,dp,dq⟩⟩⟩

theorem exclusive_bound (T S : Finset ℕ) :
    (touched T S).card≤ S.card+(shared T S).card := by
  classical
  let E:=touched T S\shared T S
  have witness (p : ℕ) (m : p∈E) : ∃u∈S,u∣ p+1 := by
    obtain ⟨_,u,um⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact ⟨u,mem_filter.mp um⟩
  let f (p : ℕ) := if h : p∈E then (witness p h).choose else 0
  have use' (p : ℕ) (m : p∈E) : f p∈S ∧ f p∣ p+1 := by
    simpa only [f,dif_pos m] using (witness p m).choose_spec
  have incl : Set.MapsTo f (↑E) (↑S) := fun p hp => (use' p hp).1
  have inj : Set.InjOn f (↑E) := by
    intro p pm q qm eq
    by_contra ne
    have pt := (mem_filter.mp (mem_sdiff.mp pm).1).1
    have qt := (mem_filter.mp (mem_sdiff.mp qm).1).1
    exact (mem_sdiff.mp pm).2 (mem_shared.mpr ⟨pt,q,qt,Ne.symm ne,f p,(use' p pm).1,
      (use' p pm).2,eq.symm ▸ (use' q qm).2⟩)
  have cap : E.card≤ S.card := Finset.card_le_card_of_injOn f incl inj
  have cover : touched T S⊆E∪shared T S := by
    intro p pm
    by_cases found : p∈shared T S
    · exact mem_union_right E found
    · exact mem_union_left _ (mem_sdiff.mpr ⟨pm,found⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (by omega))

noncomputable def remaining (n : ℕ) (S : Finset ℕ) := (extras n S).erase 19423

theorem ordinary_cover {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    ordinary n⊆remaining n S∪insert 19423 fixed := by
  intro p pm
  obtain ⟨hp,p2,_,pn,e⟩ := (ordinary_mem h.2).mp (List.mem_toFinset.mp pm)
  by_cases inF : p∈insert 19423 fixed
  · exact mem_union_right _ inF
  · have ne : p≠19423 := fun eq => inF (eq ▸ mem_insert_self _ _)
    have nf : p∉fixed := fun m => inF (mem_insert_of_mem m)
    have outside : p∉S := fun m => by
      have val := (hp.pow_dvd_iff_le_factorization h.2.ne').mp ((hs p).mp m).2.2
      omega
    exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩⟩,outside⟩,nf⟩⟩)

theorem charged_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    (charged n S).card≤ S.card+(shared (remaining n S) S).card+10 := by
  let T:=remaining n S
  let F:=insert 19423 fixed
  have cover : charged n S⊆touched T S∪F := by
    intro p pm
    obtain ⟨o,hit⟩ := mem_filter.mp pm
    rcases mem_union.mp (ordinary_cover h hs o) with t|f
    · exact mem_union_left _ (mem_filter.mpr ⟨t,hit⟩)
    · exact mem_union_right _ f
  have fc : F.card=10 := by decide
  change (charged n S).card≤ S.card+(shared T S).card+10
  have cap := exclusive_bound T S
  exact (card_le_card cover).trans ((card_union_le _ _).trans (by omega))

theorem finite_suppliers {n m g k : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (single : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (size : S.card≤ m)
    (breaks : gaps (ordinaryList n)≤ g) (suppliers : (shared (remaining n S) S).card≤ k) :
    padicValNat 2 n≤ runHorizon 3 2 (2*g+(m+k+10)+2+2*m) :=
  exponent_by_charged_gaps h two three single hs size breaks (by
    have bound := charged_bound h hs
    omega)


theorem gaps_zip (l : List ℕ) :
    gaps l=((l.zip l.tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _ = (if x∣ y+1 then 0 else 1)+gaps (y::ys) := rfl
      _ = _ := by
        rw [gaps_zip (y::ys)]
        by_cases h : x∣ y+1 <;> simp [h,Nat.add_comm]


noncomputable def breaks (n : ℕ) :=
  let l:=publicList n
  ((l.zip l.tail).filter fun t => decide (¬t.1∣ t.2+1)).length

theorem breaks_eq {n : ℕ} (positive : 0< n) : breaks n=gaps (ordinaryList n) := by
  rw [gaps_zip,list_eq_public positive]
  rfl

theorem small_breaks {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) : breaks n≤(remaining n S).card+10 := by
  have cap := (card_le_card (ordinary_cover h hs)).trans (card_union_le _ _)
  have fc : (insert 19423 fixed).card=10 := by decide
  rw [fc] at cap
  have len : (ordinary n).card=(ordinaryList n).length :=
    List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)
  rw [len] at cap
  rw [breaks,←list_eq_public h.2]
  exact (List.length_filter_le _ _).trans ((by simp : ((ordinaryList n).zip (ordinaryList n).tail).length≤(ordinaryList n).length).trans cap)

theorem bounded_or_sparse {n m g k : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (single : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (size : S.card≤ m)
    (case' : (remaining n S).card≤ g ∨ breaks n≤ g ∧ (shared (remaining n S) S).card≤ k) :
    padicValNat 2 n≤ runHorizon 3 2 (2*(g+10)+(m+(g+k)+10)+2+2*m) := by
  apply finite_suppliers h two three single hs size
  · rw [←breaks_eq h.2]
    rcases case' with fewer|⟨few,_⟩
    · have b := small_breaks h hs
      omega
    · omega
  · rcases case' with fewer|⟨_,few⟩
    · have m : (shared (remaining n S) S)⊆remaining n S := filter_subset _ _
      have t := card_le_card m
      omega
    · omega

end OMA.Large128.Shared19423

end

noncomputable section

/- Physical supplier data and the finite-support alternative for 19423. -/
namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass
abbrev P : ℕ := 59649589127497217
abbrev Q : ℕ := 5704689200685129054721
noncomputable def Physical (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈fixed,p∣ n) ∧ padicValNat 2 n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧
    P∈S ∧ Q∈S ∧ (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 19423 fixed) ∧
    ¬16381∣ n ∧ 19423∣ n

noncomputable def Structure19423 (n : ℕ) (S : Finset ℕ) :=
    let X := remaining n S
    3≤ S.card ∧ S.card≤954000000 ∧ 100000000001/100000000000<(∏p∈S,(1+5/(p:ℚ))) ∧
    1942446973841/1942400000000≤(∏p∈X,(1+(p:ℚ))/p) ∧ (∃z∈S\{P,Q},z≤500004191228*(S.card-2)) ∧
    (S.card=3 → ∃z∈S,25000≤ z ∧ z≤500004191222 ∧ S=insert z {P,Q}) ∧
    3≤ X.card ∧ (∀p∈X,p.Prime ∧ 50000≤ p) ∧
    (X.card=3 → ∃p∈X,(∀q∈X,p≤ q) ∧ p≤124021 ∧ ∃u∈S,u≤62011 ∧ (p+1=2*u ∨ p+1=4*u)) ∧
    (∀p∈X,(∀q∈X,p≤ q) → p≤239044 → (p∈({126943,131071,155383}:Finset ℕ) ∨
      ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u)) ∧
    ((∃p∈X,∀u∈S,¬u∣ p+1) ∨ (shared X S).Nonempty)


theorem structural {n : ℕ} {S : Finset ℕ} (inputs : Physical n S) : Structure19423 n S := by
  obtain ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩ := inputs
  have floor (u : ℕ) (um : u∈S) := (size u um).1
  have ha : 128≤ padicValNat 2 n := by omega
  obtain ⟨mass,lim,_⟩ := Kernel19423.actual h hs size fd rem adm pS loc hit
  obtain ⟨z,zIn,zCut⟩ := Refined19423.rank_cut pS qS mass
  have sub : Refined19423.core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  have rank := card_le_card (insert_subset_iff.mpr ⟨(mem_sdiff.mp zIn).1,sub⟩)
  rw [card_insert_of_notMem (mem_sdiff.mp zIn).2,show Refined19423.core.card=2 by decide] at rank
  obtain ⟨simple,massX⟩ := With19423.remaining_bounds h hs floor fd ha thin hit off
  have total := With19423.four_with_19423 h hs floor fd ha thin hit off
  have remNot : 19423∉S := fun hm => (by have x:=floor _ hm; omega)
  have paid : 19423∈extras n S := mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,hit,h.2.ne'⟩⟩,remNot⟩,by decide⟩
  have card : (remaining n S).card=(extras n S).card-1 := card_erase_of_mem paid
  refine ⟨rank,lim,mass,massX,⟨z,zIn,zCut⟩,?_,by omega,simple,?_,?_,?_⟩
  · intro three
    obtain ⟨u,uS,base,cut,_,eq⟩ := Refined19423.exact_three pS qS three floor mass
    exact ⟨u,uS,base,cut,eq⟩
  · intro few
    apply With19423.raw_four_small_kernel h hs floor fd ha thin hit off
    change (remaining n S).card=3 at few
    omega
  · intro p pm least upper
    rcases With19423.raw_least_options h hs floor fd hit pm least (simple p pm).2 upper with vals|forms
    · left
      simpa only [mem_insert,mem_singleton] using vals
    · exact Or.inr forms
  · rcases With19423.raw_kernel_dilemma h hs floor fd ha thin hit off with free|both
    · exact Or.inl free
    · obtain ⟨p,pm,q,qm,ne,u,um,dp,dq⟩ := both
      exact Or.inr ⟨p,mem_shared.mpr ⟨pm,q,qm,ne.symm,u,um,dp,dq⟩⟩

theorem transfer (g k : ℕ) :
    ∃A : ℕ,∀n S,Physical n S → Structure19423 n S ∧
      ((remaining n S).card≤ g ∨ breaks n≤ g ∧ (shared (remaining n S) S).card≤ k →
        padicValNat 2 n≤ A) := by
  refine ⟨WholeRuns.runHorizon 3 2 (2*(g+10)+(954000000+(g+k)+10)+2+2*954000000),?_⟩
  intro n S input
  have facts := structural input
  refine ⟨facts,?_⟩
  intro restrictions
  obtain ⟨h,hs,size,fd,r,_,_,_,_,_,_,_⟩ := input
  have two : 2∣ n := dvd_of_one_le_padicValNat (by omega : 1≤ padicValNat 2 n)
  have three := fd 3 (by decide)
  have positive := Nat.prime_three.factorization_pos_of_dvd h.2.ne' three
  have small : n.factorization 3≤1 := by
    by_contra! large
    have inS := (hs 3).mpr ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr large⟩
    exact (by decide : ¬25000≤3) (size 3 inS).1
  exact bounded_or_sparse h two three (Nat.le_antisymm small positive) hs facts.2.1 restrictions

end OMA.Large128.Shared19423

end

/-- The concrete supplier normalization and the transfer to a uniform two-adic bound. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1.H1 := OMA.Large128.Shared19423.transfer
