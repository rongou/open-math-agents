import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A prime-power unit-count sieve for A230718. For any odd prime p with
p-1 dividing n, the count of bases prime to p equals the endpoint's
unit indicator modulo p^(1+v_p(n)). At p=3 and p=5 this excludes the exponent
families n=2*3^b and n=4*5^b for positive b, using endpoint bounds from
the last three and five powers respectively. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R11

open Finset

private def unitBit (p x : ℕ) : ℕ := if p ∣ x then 0 else 1

private theorem val_lt_self {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    padicValNat p n < n := by
  let : Fact p.Prime := ⟨hp⟩
  have hh (t : ℕ) : t < p^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul_left (p^t) hp.two_le
      omega
  by_contra! h
  have hd : p^n ∣ n := (padicValNat_dvd_iff_le hn.ne').mpr h
  exact (not_le_of_gt (hh n)) (Nat.le_of_dvd hn hd)

private theorem unit_pow_mod {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 0 < n)
    (hd : p-1 ∣ n) (x : ℕ) : x^n ≡ unitBit p x [MOD p^(padicValNat p n+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : p ∣ x
  · rw [unitBit,if_pos hx,Nat.modEq_zero_iff_dvd]
    exact (pow_dvd_pow p (by have := val_lt_self hp hn; omega)).trans (pow_dvd_pow_of_dvd hx n)
  rw [unitBit,if_neg hx]
  by_cases hx1 : x = 1
  · simp [hx1,Nat.ModEq]
  have hx2 : 1 < x := by
    by_contra! h
    have hh : x = 0 := by omega
    exact hx (hh ▸ dvd_zero p)
  let a := x^(p-1)
  have hpa : 1 < a := by
    simpa [a] using Nat.pow_lt_pow_left hx2 (by have := hp.two_le; omega : p-1 ≠ 0)
  have hmod : a ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hz : (x:ZMod p) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff x p).mp h)
    simpa [a] using ZMod.pow_card_sub_one_eq_one hz
  have ha : p ∣ a-1 := ((Nat.modEq_iff_dvd' hpa.le).mp hmod.symm)
  have hno : ¬ p ∣ a := by
    intro h
    have hh := (Nat.modEq_zero_iff_dvd.mpr h).symm.trans hmod
    have hp1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp hh.symm
    exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide) hp1)
  obtain ⟨m,hm⟩ := hd
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm; omega
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hv : padicValNat p n = padicValNat p m := by
    rw [hm,padicValNat.mul hp0 hm0,padicValNat.eq_zero_of_not_dvd,zero_add]
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) h
    omega
  have hl := padicValNat.pow_sub_pow (hp.odd_of_ne_two ho) hpa ha hno hm0
  have hl' : padicValNat p (a^m-1) = padicValNat p (a-1) + padicValNat p m := by simpa using hl
  have ht : 1 ≤ padicValNat p (a-1) := (padicValNat_dvd_iff_le (by omega : a-1 ≠ 0)).mp
    (by simpa using ha)
  have hpow : 1 < a^m := by simpa using Nat.pow_lt_pow_left hpa hm0
  have hdvd : p^(padicValNat p n+1) ∣ a^m-1 :=
    (padicValNat_dvd_iff_le (by omega : a^m-1 ≠ 0)).mpr (by omega)
  rw [show x^n = a^m by rw [hm,pow_mul]]
  exact ((Nat.modEq_iff_dvd' hpow.le).mpr hdvd).symm

/-- Count the terms not divisible by p, modulo one more power of p than
divides the exponent. The endpoint need not be divisible by p. -/
theorem prime_unit_count {p n k N : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 0 < n)
    (hd : p-1 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (∑ i ∈ Ico k N, unitBit p i) ≡ unitBit p N [MOD p^(padicValNat p n+1)] := by
  have hsum : (∑ i ∈ Ico k N, i^n) ≡ ∑ i ∈ Ico k N, unitBit p i [MOD p^(padicValNat p n+1)] :=
    Nat.ModEq.sum (fun i _ => unit_pow_mod hp ho hn hd i)
  rw [hs] at hsum
  exact hsum.symm.trans (unit_pow_mod hp ho hn hd N)

private theorem units_prefix_three (N : ℕ) :
    (∑ i ∈ range N, unitBit 3 i) = N-(N+2)/3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, unitBit]
    by_cases h : 3 ∣ N
    · rw [if_pos h]
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    · rw [if_neg h]
      have hm : N%3 ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      omega

private theorem units_three_interval {k N : ℕ} (hk : k ≤ N) :
    (∑ i ∈ Ico k N, unitBit 3 i) = (N-k) - ((N+2)/3-(k+2)/3) := by
  have hh := sum_range_add (unitBit 3) k (N-k)
  rw [Nat.add_sub_of_le hk,units_prefix_three,units_prefix_three] at hh
  rw [sum_Ico_eq_sum_range]
  omega

private theorem two_terms_eq {n k N : ℕ} (hk : k+2 = N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : (N-1)^n+(N-2)^n = N^n := by
  rw [sum_Ico_eq_sum_range,show N-k=2 by omega, show (2:ℕ)=1+1 by decide,
    sum_range_succ,sum_range_one,show k+1=N-1 by omega,show k+0=N-2 by omega,add_comm] at hs
  exact hs

private theorem at_least_three {n k N : ℕ} (hN : 3 ≤ N) (hk : k+2 ≤ N)
    (hd : 3 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : k+3 ≤ N := by
  by_contra! ht
  have he := two_terms_eq (by omega : k+2 = N) hs
  obtain ⟨m,hm⟩ := hd
  have hn : n=m*3 := by omega
  simp only [hn,pow_mul] at he
  exact fermatLastTheoremThree _ _ _ (pow_ne_zero _ (by omega))
    (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)) he

private theorem three_term_endpoint_bound {n N : ℕ} (hn : 0 < n) (hd : 6 ∣ n) (hN : 0 < N)
    (hs : (N-1)^n+(N-2)^n+(N-3)^n ≤ N^n) : N < 2*n := by
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*6 := by omega
  by_contra! h
  have hrN : 12*(r+1) ≤ N := by omega
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb (d : ℕ) (hd : d ≤ 4) : (12-d)*V ≤ 12*(N-d)^(r+1) := by
    have hc := OMA.R_OeisA230718_conjecture_R1.power_drop N d r
    change V ≤ (N-d)^(r+1) + (r+1)*d*N^r at hc
    have hw := Nat.mul_le_mul_right (d*N^r) hrN
    have hsub : 12-d+d = 12 := by omega
    nlinarith only [hc, hw, heq, hsub, congrArg (· * V) hsub,
      congrArg (d * ·) heq]
  have h₁ := Nat.pow_le_pow_left (hb 1 (by decide)) 6
  have h₂ := Nat.pow_le_pow_left (hb 2 (by decide)) 6
  have h₃ := Nat.pow_le_pow_left (hb 3 (by decide)) 6
  simp only [mul_pow] at h₁ h₂ h₃
  norm_num only [Nat.reduceSub, Nat.reducePow] at h₁ h₂ h₃
  simp only [hn', pow_mul] at hs
  change ((N-1)^(r+1))^6 + ((N-2)^(r+1))^6 + ((N-3)^(r+1))^6 ≤ V^6 at hs
  have hV : 0 < V^6 := pow_pos (pow_pos hN _) _
  omega

private theorem three_terms_fit {n k N : ℕ} (hk : k+3 ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-1)^n+(N-2)^n+(N-3)^n ≤ N^n := by
  have hsub : ({N-1,N-2,N-3} : Finset ℕ) ⊆ Ico k N := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x^n) hsub
    (fun x _ _ => Nat.zero_le (x^n))
  rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega), sum_singleton, hs] at h
  omega

/-- No positive-power-of-three multiple of two is a solution exponent. -/
theorem no_twice_three_power {n k N : ℕ} (hN : 3 ≤ N) (hk : k+2 ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∀ b : ℕ, 0 < b → n ≠ 2*3^b := by
  intro b hb heq
  have hP : (3:ℕ) ≤ 3^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 1 ≤ b by omega)
  have hn : 0 < n := by omega
  have hd : 6 ∣ n := by
    rw [heq]
    change 2*3^1 ∣ 2*3^b
    exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega))
  have hk3 := at_least_three hN hk ((by decide : 3 ∣ 6).trans hd) hs
  have hupper := three_term_endpoint_bound hn hd (by omega) (three_terms_fit hk3 hs)
  have hval : padicValNat 3 n = b := by
    rw [heq,padicValNat.mul (by decide : (2:ℕ)≠0) (by positivity),padicValNat.pow,padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ (2:ℕ))]
    simp
  let C := ∑ i ∈ Ico k N, unitBit 3 i
  have hc : C = (N-k) - ((N+2)/3-(k+2)/3) := units_three_interval (by omega : k ≤ N)
  have hc₂ : 2 ≤ C := by omega
  have hbit : unitBit 3 N ≤ 1 := by unfold unitBit; split <;> omega
  have hpos : 0 < C-unitBit 3 N := by omega
  have hh := prime_unit_count (by decide : Nat.Prime 3) (by decide) hn
    ((by decide : 3-1 ∣ 6).trans hd) hs
  change C ≡ unitBit 3 N [MOD 3^(padicValNat 3 n+1)] at hh
  rw [hval] at hh
  have hdiv := (Nat.modEq_iff_dvd' (show unitBit 3 N ≤ C by omega)).mp hh.symm
  have hlow := Nat.le_of_dvd hpos hdiv
  rw [pow_succ] at hlow
  omega

private theorem units_prefix_five (N : ℕ) :
    (∑ i ∈ range N, unitBit 5 i) = N-(N+4)/5 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, unitBit]
    by_cases h : 5 ∣ N
    · rw [if_pos h]
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    · rw [if_neg h]
      have hm : N%5 ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      omega

private theorem units_five_interval {k N : ℕ} (hk : k ≤ N) :
    (∑ i ∈ Ico k N, unitBit 5 i) = (N-k) - ((N+4)/5-(k+4)/5) := by
  have hh := sum_range_add (unitBit 5) k (N-k)
  rw [Nat.add_sub_of_le hk,units_prefix_five,units_prefix_five] at hh
  rw [sum_Ico_eq_sum_range]
  omega

private theorem at_least_three_of_four_dvd {n k N : ℕ} (hN : 3 ≤ N) (hk : k+2 ≤ N)
    (hd : 4 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : k+3 ≤ N := by
  by_contra! ht
  have he := two_terms_eq (by omega : k+2 = N) hs
  obtain ⟨m,hm⟩ := hd
  have hn : n=m*4 := by omega
  simp only [hn,pow_mul] at he
  exact fermatLastTheoremFour _ _ _ (pow_ne_zero _ (by omega))
    (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)) he

private theorem five_term_endpoint_bound {n N : ℕ} (hn : 0 < n) (hd : 20 ∣ n) (hN : 0 < N)
    (hs : (N-1)^n+(N-2)^n+(N-3)^n+(N-4)^n+(N-5)^n ≤ N^n) : 20*N < 31*n := by
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*20 := by omega
  by_contra! h
  have hrN : 31*(r+1) ≤ N := by omega
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb (d : ℕ) (hd : d ≤ 5) : (31-d)*V ≤ 31*(N-d)^(r+1) := by
    have hc := OMA.R_OeisA230718_conjecture_R1.power_drop N d r
    change V ≤ (N-d)^(r+1) + (r+1)*d*N^r at hc
    have hw := Nat.mul_le_mul_right (d*N^r) hrN
    have hsub : 31-d+d = 31 := by omega
    nlinarith only [hc, hw, heq, hsub, congrArg (· * V) hsub,
      congrArg (d * ·) heq]
  have h₁ := Nat.pow_le_pow_left (hb 1 (by decide)) 20
  have h₂ := Nat.pow_le_pow_left (hb 2 (by decide)) 20
  have h₃ := Nat.pow_le_pow_left (hb 3 (by decide)) 20
  have h₄ := Nat.pow_le_pow_left (hb 4 (by decide)) 20
  have h₅ := Nat.pow_le_pow_left (hb 5 (by decide)) 20
  simp only [mul_pow] at h₁ h₂ h₃ h₄ h₅
  norm_num only [Nat.reduceSub, Nat.reducePow] at h₁ h₂ h₃ h₄ h₅
  simp only [hn', pow_mul] at hs
  change ((N-1)^(r+1))^20 + ((N-2)^(r+1))^20 + ((N-3)^(r+1))^20 +
    ((N-4)^(r+1))^20 + ((N-5)^(r+1))^20 ≤ V^20 at hs
  have hV : 0 < V^20 := pow_pos (pow_pos hN _) _
  omega

private theorem five_terms_fit {n k N : ℕ} (hk : k+5 ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-1)^n+(N-2)^n+(N-3)^n+(N-4)^n+(N-5)^n ≤ N^n := by
  have hsub : ({N-1,N-2,N-3,N-4,N-5} : Finset ℕ) ⊆ Ico k N := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x^n) hsub
    (fun x _ _ => Nat.zero_le (x^n))
  iterate 4 rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega)] at h
  rw [sum_singleton, hs] at h
  omega

/-- No positive-power-of-five multiple of four is a solution exponent. -/
theorem no_four_times_five_power {n k N : ℕ} (hN : 3 ≤ N) (hk0 : 1 ≤ k)
    (hk : k+2 ≤ N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∀ b : ℕ, 0 < b → n ≠ 4*5^b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro b hb heq
  have hP : (5:ℕ) ≤ 5^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) (show 1 ≤ b by omega)
  have hn : 0 < n := by omega
  have hd : 20 ∣ n := by
    rw [heq]
    change 4*5^1 ∣ 4*5^b
    exact Nat.mul_dvd_mul_left 4 (pow_dvd_pow 5 (by omega))
  have hk3 := at_least_three_of_four_dvd hN hk ((by decide : 4 ∣ 20).trans hd) hs
  have hval : padicValNat 5 n = b := by
    rw [heq,padicValNat.mul (by decide : (4:ℕ)≠0) (by positivity),padicValNat.pow,padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ (4:ℕ))]
    simp
  let C := ∑ i ∈ Ico k N, unitBit 5 i
  have hc : C = (N-k) - ((N+4)/5-(k+4)/5) := units_five_interval (by omega : k ≤ N)
  have hc₂ : 2 ≤ C := by omega
  have hbit : unitBit 5 N ≤ 1 := by unfold unitBit; split <;> omega
  have hpos : 0 < C-unitBit 5 N := by omega
  have hh := prime_unit_count (by decide : Nat.Prime 5) (by decide) hn
    ((by decide : 5-1 ∣ 20).trans hd) hs
  change C ≡ unitBit 5 N [MOD 5^(padicValNat 5 n+1)] at hh
  rw [hval] at hh
  have hdiv := (Nat.modEq_iff_dvd' (show unitBit 5 N ≤ C by omega)).mp hh.symm
  have hlow := Nat.le_of_dvd hpos hdiv
  rw [pow_succ] at hlow
  have hk5 : k+5 ≤ N := by omega
  have hupper := five_term_endpoint_bound hn hd (by omega : 0 < N) (five_terms_fit hk5 hs)
  omega

private def PrimeUnitConditions (n k N : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → p-1 ∣ n →
    (∑ i ∈ Ico k N, unitBit p i) ≡ unitBit p N [MOD p^(padicValNat p n+1)]) ∧
  (∀ b : ℕ, 0 < b → n ≠ 2*3^b ∧ n ≠ 4*5^b)

private def PrimeUnitObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    PrimeUnitConditions n k N

def H1 : Prop := PrimeUnitObstruction

theorem unit_count_test : H1 := by
  intro n k N hn hN hk _ hs
  have hh := (mem_Icc.mp hk).2
  exact ⟨fun _ hp ho hd => prime_unit_count hp ho (by omega) hd hs,
    fun b hb => ⟨no_twice_three_power hN (by omega) hs b hb,
      no_four_times_five_power hN (mem_Icc.mp hk).1 (by omega) hs b hb⟩⟩

def H2 : Prop :=
  PrimeUnitObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧ PrimeUnitConditions n k N

-- Parent endpoint bound and divisibility reduction: @ArtemCherbaev.
theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1.H1 := by
  intro htest hsearch
  obtain ⟨n,N,k,hn,hN,hk,hp,he,_⟩ := hsearch htest
  refine ⟨n,N,k,hn,hN,hk,hp,?_⟩
  intro p hmem
  obtain ⟨hp',_,hN0⟩ := Nat.mem_primeFactors.mp hmem
  rw [he]
  apply (hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hN0)).mpr
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- With the parent prefix bound, already proved separately, the restriction
does not discard any possible solution. -/
theorem restricted_witness_iff (hprefix : OMA.R_OeisA230718_conjecture_R1.H2) :
    H2 ↔ OMA.R_OeisA230718_conjecture_R1.H1 := by
  refine ⟨main unit_count_test, ?_⟩
  rintro ⟨n,N,k,hn,hN,hk,hpair,hd⟩ htest
  let S := ∑ i ∈ Ico k N, i^n
  have ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hpos : 0 < S := lt_of_lt_of_le (pow_pos (by omega : 0 < k) n)
    (single_le_sum (fun i _ => Nat.zero_le (i^n)) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have hpre : S ≤ ∑ i ∈ range N, i^n := by
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => Nat.zero_le (i^n))
  have hslt := hpre.trans_lt (hprefix n N hn hN hbound hpair)
  have hdiv : N^n ∣ S := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero n (by omega)) hpos.ne').mp
    intro p hp
    by_cases hpd : p ∣ N
    · have h := hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)
      simpa [Nat.factorization_pow,S] using (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpd]
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro hh; simp [hh] at hq; omega
    have hh := Nat.mul_le_mul_left (N^n) (show 2 ≤ q by omega)
    rw [Nat.mul_comm (N^n) 2] at hh
    omega
  have he : S = N^n := by simpa [hq1] using hq
  exact ⟨n,N,k,hn,hN,hk,hpair,he,htest n k N hn hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R11
