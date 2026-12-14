import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A consecutive-block form of the odd-prime Carlitz–von Staudt congruence
determines which odd prime factors of the two consecutive suffix lengths
can divide the endpoint of a putative witness. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R20

open Finset

private def span (n x l : ℕ) : ℕ := ∑ i ∈ range l, (x+i)^n

private theorem span_add (n x l m : ℕ) :
    span n x (l+m) = span n x l + span n (x+l) m := by
  simp only [span,sum_range_add,add_assoc]

private theorem span_chunks (n x b q : ℕ) :
    span n x (b*q) = ∑ j ∈ range q, span n (x+b*j) b := by
  induction q with
  | zero => simp [span]
  | succ q ih => rw [Nat.mul_succ,span_add,ih,sum_range_succ]

private def window (p n x l : ℕ) : ZMod p :=
  ∑ i ∈ range l, ((x+i : ℕ) : ZMod p)^n

private theorem span_cast (p n x l : ℕ) : (span n x l : ZMod p) = window p n x l := by
  simp only [span,window,Nat.cast_sum,Nat.cast_pow]

private theorem window_add (p e x l m : ℕ) :
    window p e x (l+m) = window p e x l + window p e (x+l) m := by
  simp only [window,sum_range_add,add_assoc]

private theorem window_step (p e x l : ℕ) :
    window p e (x+1) l =
      window p e x l - (x : ZMod p)^e + ((x+l : ℕ) : ZMod p)^e := by
  have ha := window_add p e x 1 l
  have hb := window_add p e x l 1
  rw [Nat.add_comm 1 l] at ha
  simp only [window,sum_range_one,add_zero] at ha hb
  unfold window
  linear_combination hb - ha

private theorem prime_window (p n x : ℕ) :
    window p n x p = window p n 0 p := by
  induction x with
  | zero => rfl
  | succ x ih =>
      rw [window_step,Nat.cast_add,ZMod.natCast_self,add_zero,sub_add_cancel,ih]

private theorem block_start (p n x : ℕ) :
    span n x p ≡ span n 0 p [MOD p] := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by rw [span_cast,span_cast,prime_window])

-- Square-zero power expansion adapted from @damred (PR #259966).
private theorem pow_shift_sqzero {R : Type*} [CommRing R] (x y : R)
    (hy : y^2 = 0) (n : ℕ) :
    (x+y)^n = x^n + (n : R)*x^(n-1)*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    · have hpred : n - 1 + 1 = n := by omega
      have hxp : x^(n-1)*x = x^n := by rw [← pow_succ, hpred]
      simp only [pow_succ (x+y), ih, Nat.cast_succ, Nat.add_sub_cancel]
      calc
        _ = x^n*x + (n:R)*(x^(n-1)*x)*y + x^n*y + (n:R)*x^(n-1)*y^2 := by ring
        _ = _ := by rw [hy, hxp, pow_succ x n]; ring

private theorem dvd_sum_indices {p : ℕ} (ho : Odd p) :
    p ∣ ∑ i ∈ range p, i := by
  obtain ⟨t,ht⟩ := ho
  have h2 : 2 ∣ p-1 := ⟨t,by omega⟩
  rw [sum_range_id,Nat.mul_div_assoc _ h2]
  exact dvd_mul_right _ _

private theorem prime_power_step (n x p a : ℕ) (ho : Odd p) :
    span n x (p^(a+2)) ≡ p*span n x (p^(a+1)) [MOD p^(a+2)] := by
  let m := p^(a+2)
  let b := p^(a+1)
  have hm : m=b*p := by dsimp [m,b]; rw [pow_succ]
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  change (span n x m : ZMod m) = (p*span n x b : ℕ)
  have hb2 : (b : ZMod m)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    change p^(a+2) ∣ (p^(a+1))^2
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hj0 : (b : ZMod m)*(∑ j ∈ range p, (j : ZMod m)) = 0 := by
    obtain ⟨q,hq⟩ := dvd_sum_indices ho
    rw [← Nat.cast_sum,hq,← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [hm,← Nat.mul_assoc]
    exact dvd_mul_right _ _
  rw [hm,span_chunks]
  -- Use the original modulus on both sides, independently of the chunk length.
  change ((∑ j ∈ range p, span n (x+b*j) b : ℕ) : ZMod m) =
    ((p*span n x b : ℕ) : ZMod m)
  simp only [Nat.cast_sum,Nat.cast_mul,span_cast,window]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hx (j : ℕ) :
      ((x+b*j+i : ℕ) : ZMod m)^n =
        ((x+i : ℕ) : ZMod m)^n +
          (n : ZMod m)*((x+i : ℕ) : ZMod m)^(n-1)*(b : ZMod m)*(j : ZMod m) := by
    rw [show x+b*j+i = (x+i)+b*j by omega,Nat.cast_add,Nat.cast_mul,pow_shift_sqzero]
    · ring
    · rw [mul_pow,hb2,zero_mul]
  simp only [hx,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [mul_assoc ((n : ZMod m)*((x+i : ℕ) : ZMod m)^(n-1)) _ _,hj0,mul_zero,add_zero]

private theorem prime_power_block (n x p a : ℕ) (ho : Odd p) :
    span n x (p^(a+1)) ≡ p^a*span n 0 p [MOD p^(a+1)] := by
  induction a with
  | zero => simpa only [zero_add,pow_one,pow_zero,one_mul] using block_start p n x
  | succ a ih =>
      refine (prime_power_step n x p a ho).trans ?_
      simpa only [pow_succ',mul_assoc] using ih.mul_left' p

/-- The block formula holds for every starting point and every number of blocks. -/
theorem consecutive_power_sum_mod_pow (n x p a q : ℕ) (ho : Odd p) :
    span n x (p^(a+1)*q) ≡ p^a*q*span n 0 p [MOD p^(a+1)] := by
  induction q with
  | zero => simp only [mul_zero,zero_mul,span,sum_range_zero]; exact Nat.ModEq.refl _
  | succ q ih =>
      rw [Nat.mul_succ,span_add]
      have h := ih.add (prime_power_block n (x+p^(a+1)*q) p a ho)
      simpa only [Nat.mul_succ,add_mul] using h

private theorem full_field_sum {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    (∑ z : ZMod p, z^n) = if (p-1) ∣ n then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun z => z,Units.val_injective⟩
  have hm : univ.map φ = univ \ ({0} : Finset (ZMod p)) := by
    ext z
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,
      mem_singleton,φ] using! (isUnit_iff_ne_zero (a := z))
  calc
    _ = ∑ z ∈ univ \ ({0} : Finset (ZMod p)), z^n := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ,sum_singleton,zero_pow hn.ne',add_zero]
    _ = ∑ z : (ZMod p)ˣ, (z^n : ZMod p) := by simp [φ,← hm,univ.sum_map φ]
    _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) n

private theorem base_sum {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (span n 0 p : ZMod p) = if (p-1) ∣ n then -1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← full_field_sum hn,span_cast]
  simp only [window,zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  have h := Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun z : ZMod p => z^n)
  rw [← h]
  apply sum_congr rfl
  intro i _
  congr 1
  have hh := ZMod.natCast_zmod_val ((ZMod.finEquiv p) i)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  exact hh

private theorem base_dvd_iff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ∣ span n 0 p ↔ ¬ (p-1) ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff,base_sum hp hn]
  split <;> simp_all

private theorem three_linear_lt_pow (n : ℕ) : 3*n+1 < (3:ℕ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem next_power {p n x M a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : ¬ p ∣ span n 0 p) (hM : p^(a+1) ∣ M)
    (hS : p^(a+1) ∣ span n x M) : p^(a+2) ∣ M := by
  obtain ⟨q,rfl⟩ := hM
  have h := consecutive_power_sum_mod_pow n x p a q ho
  have hz : p^(a+1) ∣ p^a*q*span n 0 p :=
    Nat.modEq_zero_iff_dvd.mp (h.symm.trans hS.modEq_zero_nat)
  rw [pow_succ,Nat.mul_assoc] at hz
  have hh : p ∣ q*span n 0 p := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hz
  have hq := (hp.dvd_mul.mp hh).resolve_right hu
  obtain ⟨r,rfl⟩ := hq
  rw [← Nat.mul_assoc,← pow_succ]
  exact dvd_mul_right _ _

/-- For an odd prime dividing a block length, its divisibility of the
endpoint is determined by the exponent. If it is exceptional (its
predecessor divides the exponent), it occurs only to the first power
in the block length. -/
theorem span_prime_classify {p n k N M c : ℕ} (hp : p.Prime) (ho : Odd p)
    (hn : 0 < n) (hM : 0 < M) (hbound : M ≤ 3*n+1)
    (hc : ¬ p ∣ c) (hdiv : p ∣ M) (he : span n k M = c*N^n) :
    (p ∣ N ↔ ¬ (p-1) ∣ n) ∧ ((p-1) ∣ n → ¬ p^2 ∣ M) := by
  have hS (h : p ∣ span n k M) : p ∣ N := by
    rw [he] at h
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left hc)
  have init : p^1 ∣ M := by simpa only [pow_one] using hdiv
  have hspecial (hd : (p-1) ∣ n) : ¬ p ∣ N := by
    intro hN
    have hu : ¬ p ∣ span n 0 p := fun h => (base_dvd_iff hp hn).mp h hd
    have step {a : ℕ} (ha : a+1 ≤ n) (hM' : p^(a+1) ∣ M) : p^(a+2) ∣ M := by
      apply next_power hp ho hu hM'
      rw [he]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ ha).trans (pow_dvd_pow_of_dvd hN _)) _
    have all (a : ℕ) (ha : a ≤ n) : p^(a+1) ∣ M := by
      induction a with
      | zero => exact init
      | succ a ih => exact step ha (ih (by omega))
    have htop := Nat.le_of_dvd hM (all n le_rfl)
    have h3 : 3 ≤ p := by
      have hh := Nat.odd_iff.mp ho
      have hh' := hp.two_le
      omega
    exact (three_linear_lt_pow n).not_ge
      ((Nat.pow_le_pow_left h3 _).trans (htop.trans hbound))
  constructor
  · refine ⟨fun h hd => hspecial hd h,fun hd => hS ?_⟩
    obtain ⟨q,hq⟩ := init
    have hh := consecutive_power_sum_mod_pow n k p 0 q ho
    rw [← hq] at hh
    have hz : p ∣ p^0*q*span n 0 p :=
      dvd_mul_of_dvd_right ((base_dvd_iff hp hn).mpr hd) _
    have hh' : span n k M ≡ p^0*q*span n 0 p [MOD p] := by
      simpa only [zero_add,pow_one] using hh
    exact Nat.modEq_zero_iff_dvd.mp (hh'.trans hz.modEq_zero_nat)
  · intro hd hsq
    apply hspecial hd
    apply hS
    obtain ⟨q,hq⟩ := hsq
    have hh := consecutive_power_sum_mod_pow n k p 1 q ho
    change span n k (p^2*q) ≡ p^1*q*span n 0 p [MOD p^2] at hh
    rw [← hq] at hh
    have hz : p ∣ p^1*q*span n 0 p := by rw [pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hm : p ∣ p^2 := by simpa only [pow_one] using pow_dvd_pow p (by decide : 1 ≤ 2)
    exact Nat.modEq_zero_iff_dvd.mp ((hh.of_dvd hm).trans hz.modEq_zero_nat)

/-- For every odd prime dividing L(L+1), the exponent determines whether
it divides the endpoint. Exceptional odd primes are squarefree in L(L+1). -/
theorem length_prime_classify {p n k N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 0 < n) (hN : 0 < N) (hk : k+2 ≤ N)
    (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (hpd : p ∣ (N-k)*(N-k+1)) :
    (p ∣ N ↔ ¬ (p-1) ∣ n) ∧ ((p-1) ∣ n → ¬ p^2 ∣ (N-k)*(N-k+1)) := by
  let L := N-k
  have hL : 0 < L := by dsimp [L]; omega
  have hL' : 0 < L+1 := by omega
  have htop := OMA.R_OeisA230718_conjecture_R1.endpoint_bound hn hN hpair
  have h1 : span n k L = 1*N^n := by
    rw [one_mul]
    rw [sum_Ico_eq_sum_range] at hs
    exact hs
  have h2 : span n k (L+1) = 2*N^n := by
    have h := span_add n k L 1
    rw [show k+L=N by dsimp [L]; omega] at h
    rw [h1,one_mul] at h
    simpa [span,two_mul] using h
  have hc1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hc2 : ¬ p ∣ 2 := by
    intro ht
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ht
    have := hp.two_le
    exact hp2 (by omega)
  change p ∣ L*(L+1) at hpd
  change (p ∣ N ↔ ¬ (p-1) ∣ n) ∧ ((p-1) ∣ n → ¬ p^2 ∣ L*(L+1))
  have ho := hp.odd_of_ne_two hp2
  have h1bound : L ≤ 3*n+1 := by dsimp [L]; omega
  have h2bound : L+1 ≤ 3*n+1 := by dsimp [L]; omega
  have apart (h : p ∣ L) : ¬p ∣ L+1 := by
    intro h'
    have hh := Nat.dvd_sub h' h
    exact hc1 (by simpa only [Nat.add_sub_cancel_left] using hh)
  rcases hp.dvd_mul.mp hpd with h|h
  · have hh := span_prime_classify hp ho hn hL h1bound hc1 h h1
    refine ⟨hh.1,fun hd hsq => hh.2 hd ?_⟩
    exact ((hp.coprime_iff_not_dvd.mpr (apart h)).pow_left 2).dvd_of_dvd_mul_right hsq
  · have hh := span_prime_classify hp ho hn hL' h2bound hc2 h h2
    refine ⟨hh.1,fun hd hsq => hh.2 hd ?_⟩
    have hn' : ¬p ∣ L := fun ht => apart ht h
    exact ((hp.coprime_iff_not_dvd.mpr hn').pow_left 2).dvd_of_dvd_mul_left hsq

private def forcedPart (n L : ℕ) : ℕ :=
  ∏ p ∈ (L*(L+1)).primeFactors with ¬(p-1) ∣ n, p

private def exceptionalPart (n L : ℕ) : ℕ :=
  ∏ p ∈ (L*(L+1)).primeFactors with (p-1) ∣ n, p

/-- All the nonexceptional prime factors must fit in the endpoint at once. -/
theorem forcedPart_dvd {n k N : ℕ} (hn : 0 < n) (hN : 0 < N) (hk : k+2 ≤ N)
    (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    forcedPart n (N-k) ∣ N := by
  have hsub : ((N-k)*(N-k+1)).primeFactors.filter (fun p => ¬(p-1) ∣ n) ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hmem,hd⟩ := mem_filter.mp h
    obtain ⟨hp,hpr,_⟩ := Nat.mem_primeFactors.mp hmem
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact hd (by simp)
    exact Nat.mem_primeFactors.mpr
      ⟨hp,(length_prime_classify hp hp2 hn hN hk hpair hs hpr).1.mpr hd,hN.ne'⟩
  exact (prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub).trans (Nat.prod_primeFactors_dvd N)

/-- On squarefree consecutive lengths, the exceptional prime factors
must account for the entire excess over the endpoint bound. -/
theorem squarefree_length_bound {n k N : ℕ} (hn : 0 < n) (hN : 0 < N) (hk : k+2 ≤ N)
    (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (hSq : Squarefree ((N-k)*(N-k+1))) :
    (N-k)*(N-k+1) ≤ 3*n*exceptionalPart n (N-k) := by
  let L := N-k
  have hd := forcedPart_dvd hn hN hk hpair hs
  have hb := OMA.R_OeisA230718_conjecture_R1.endpoint_bound hn hN hpair
  have hprod : exceptionalPart n L * forcedPart n L = L*(L+1) := by
    unfold exceptionalPart forcedPart
    rw [prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hSq]
  change L*(L+1) ≤ 3*n*exceptionalPart n L
  rw [← hprod,mul_comm (exceptionalPart n L)]
  exact Nat.mul_le_mul_right _ ((Nat.le_of_dvd hN hd).trans hb)

/-- If the consecutive lengths are squarefree and have no exceptional
odd prime, their product cannot exceed six times the exponent. -/
theorem squarefree_length_bound_no_exception {n k N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hk : k+2 ≤ N) (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (hSq : Squarefree ((N-k)*(N-k+1)))
    (he : ∀ p ∈ ((N-k)*(N-k+1)).primeFactors, (p-1) ∣ n → p=2) :
    (N-k)*(N-k+1) ≤ 6*n := by
  have hh : ((N-k)*(N-k+1)).primeFactors.filter (fun p => (p-1) ∣ n) ⊆ {2} := by
    intro p hp
    obtain ⟨hp',hn'⟩ := mem_filter.mp hp
    exact mem_singleton.mpr (he p hp' hn')
  have hd : exceptionalPart n (N-k) ∣ 2 := by
    simpa [exceptionalPart] using prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hh
  have hb := squarefree_length_bound hn hN hk hpair hs hSq
  calc
    _ ≤ 3*n*exceptionalPart n (N-k) := hb
    _ ≤ (3*n)*2 := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide : 0 < 2) hd)
    _ = 6*n := by ring


private def PrimeTests (n k N : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (N-k)*(N-k+1) →
    (p ∣ N ↔ ¬ (p-1) ∣ n) ∧ ((p-1) ∣ n → ¬ p^2 ∣ (N-k)*(N-k+1))) ∧
  forcedPart n (N-k) ∣ N ∧
  (Squarefree ((N-k)*(N-k+1)) → (N-k)*(N-k+1) ≤ 3*n*exceptionalPart n (N-k))

private def PrimeObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    PrimeTests n k N

def H1 : Prop := PrimeObstruction

theorem prime_obstruction : H1 := by
  intro n k N hn hN hk hp hs
  have hk' : k+2 ≤ N := by have := (mem_Icc.mp hk).2; omega
  refine ⟨?_,forcedPart_dvd (by omega) (by omega) hk' hp hs,
    squarefree_length_bound (by omega) (by omega) hk' hp hs⟩
  intro p hpr hp2 hpl
  exact length_prime_classify hpr hp2 (by omega) (by omega) hk' hp hs hpl

def H2 : Prop :=
  PrimeObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    PrimeTests n k N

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
  refine ⟨main prime_obstruction, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R20
