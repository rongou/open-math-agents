import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! When the exponent is 2 modulo a prime's multiplicative period,
a quadratic discriminant yields a test depending only on the suffix length. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R17

open Finset

private theorem residue_power {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (hd : (p-1) ∣ n-2) (x : ZMod p) : x^n = x^2 := by
  by_cases hx : x = 0
  · simp [hx, zero_pow (show n ≠ 0 by omega)]
  · obtain ⟨q,hq⟩ := hd
    rw [show n = (p-1)*q+2 by omega, pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

private def prefixPoly {R : Type*} [CommRing R] (x : R) : R :=
  x*(x-1)*(2*x-1)

private theorem square_prefix {R : Type*} [CommRing R] (m : ℕ) :
    6 * (∑ i ∈ range m, ((i : R)^2)) = prefixPoly (m : R) := by
  induction m with
  | zero => simp [prefixPoly]
  | succ m ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      unfold prefixPoly
      ring

private theorem square_difference {R : Type*} [CommRing R] {k N : ℕ} (hk : k ≤ N) :
    6 * (∑ i ∈ Ico k N, ((i : R)^2)) = prefixPoly (N : R) - prefixPoly (k : R) := by
  rw [sum_Ico_eq_sub _ hk, mul_sub, square_prefix, square_prefix]

private def discriminant {R : Type*} [CommRing R] (L : R) : R :=
  3*L*(L+1)*(-L^2+5*L+2)

/-- The condition concerns the length, not either endpoint. -/
theorem square_length {p n N k : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (hd : (p-1) ∣ n-2) (hk : k ≤ N)
    (he : (∑ i ∈ Ico k N, i^n) = N^n) :
    IsSquare (discriminant ((N-k : ℕ) : ZMod p)) := by
  have hs := congrArg (fun y : ℕ => (y : ZMod p)) he
  push_cast at hs
  simp only [residue_power hn hd] at hs
  have h := square_difference (R := ZMod p) hk
  rw [hs] at h
  let L : ZMod p := ((N-k : ℕ) : ZMod p)
  let x : ZMod p := (N : ZMod p)
  have hk' : (k : ZMod p) = x-L := by dsimp [L,x]; rw [Nat.cast_sub hk]; ring
  change 6*x^2 = prefixPoly x - prefixPoly (k : ZMod p) at h
  rw [hk'] at h
  have hh : 6*(L-1)*x^2-6*L*(L+1)*x+L*(L+1)*(2*L+1) = 0 := by
    unfold prefixPoly at h
    linear_combination -h
  refine ⟨6*(L-1)*x-3*L*(L+1), ?_⟩
  change discriminant L = _
  unfold discriminant
  linear_combination (-6*(L-1))*hh


private def residues (p : ℕ) : Finset ℕ :=
  (range p).filter fun l =>
    ∃ z : Fin p, discriminant (l : ZMod p) = (z.val : ZMod p)*(z.val : ZMod p)

private theorem local_residue {p n N k : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (hd : (p-1) ∣ n-2) (hk : k ≤ N)
    (he : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-k)%p ∈ residues p := by
  let hp : Nat.Prime p := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
  obtain ⟨z,hz⟩ := square_length (p := p) hn hd hk he
  refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_⟩
  simpa only [ZMod.natCast_mod, ZMod.natCast_zmod_val] using hz

private def combine (m p : ℕ) (s t : Finset ℕ) : Finset ℕ :=
  (range (m*p)).filter fun l => l%m ∈ s ∧ l%p ∈ t

private theorem combine_mem {m p l : ℕ} (hm : 0 < m) (hp : 0 < p) {s t : Finset ℕ}
    (hs : l%m ∈ s) (ht : l%p ∈ t) : l%(m*p) ∈ combine m p s t := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hp)), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m p), Nat.mod_mod_of_dvd _ (dvd_mul_left p m)]
  exact ⟨hs,ht⟩

private theorem combine_card {m p : ℕ} (h : m.Coprime p) (s t : Finset ℕ) :
    (combine m p s t).card ≤ s.card*t.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun l : ℕ => (l%m,l%p))
  · intro l hl
    exact mem_product.mpr (mem_filter.mp hl).2
  · intro a ha b hb hab
    obtain ⟨ha',_⟩ := mem_filter.mp ha
    obtain ⟨hb',_⟩ := mem_filter.mp hb
    have hm : a ≡ b [MOD m] := congrArg Prod.fst hab
    have hp : a ≡ b [MOD p] := congrArg Prod.snd hab
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨hm,hp⟩).eq_of_lt_of_lt
      (mem_range.mp ha') (mem_range.mp hb')

private def sieve0 : Finset ℕ := residues 5

private theorem sieve0_card : sieve0.card ≤ 4 := by decide +kernel

private def sieve1 : Finset ℕ := combine 5 7 sieve0 (residues 7)

private theorem sieve1_card : sieve1.card ≤ 20 := by
  unfold sieve1
  have localCard : (residues 7).card = 5 := by decide +kernel
  exact (combine_card (m := 5) (p := 7) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve0_card)

private def sieve2 : Finset ℕ := combine 35 11 sieve1 (residues 11)

private theorem sieve2_card : sieve2.card ≤ 140 := by
  unfold sieve2
  have localCard : (residues 11).card = 7 := by decide +kernel
  exact (combine_card (m := 35) (p := 11) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve1_card)

private def sieve3 : Finset ℕ := combine 385 13 sieve2 (residues 13)

private theorem sieve3_card : sieve3.card ≤ 980 := by
  unfold sieve3
  have localCard : (residues 13).card = 7 := by decide +kernel
  exact (combine_card (m := 385) (p := 13) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve2_card)

private def sieve4 : Finset ℕ := combine 5005 29 sieve3 (residues 29)

private theorem sieve4_card : sieve4.card ≤ 13720 := by
  unfold sieve4
  have localCard : (residues 29).card = 14 := by decide +kernel
  exact (combine_card (m := 5005) (p := 29) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve3_card)

private def sieve5 : Finset ℕ := combine 145145 31 sieve4 (residues 31)

private theorem sieve5_card : sieve5.card ≤ 233240 := by
  unfold sieve5
  have localCard : (residues 31).card = 17 := by decide +kernel
  exact (combine_card (m := 145145) (p := 31) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve4_card)

private def sieve6 : Finset ℕ := combine 4499495 43 sieve5 (residues 43)

private theorem sieve6_card : sieve6.card ≤ 5597760 := by
  unfold sieve6
  have localCard : (residues 43).card = 24 := by decide +kernel
  exact (combine_card (m := 4499495) (p := 43) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve5_card)

/-- Candidate length residues modulo 11,802,175,385. -/
private def lengthResidues : Finset ℕ := combine 193478285 61 sieve6 (residues 61)

/-- The eight-prime sieve retains fewer than 1.6% of length residues. -/
theorem lengthResidues_card : lengthResidues.card ≤ 184726080 := by
  unfold lengthResidues
  have localCard : (residues 61).card = 33 := by decide +kernel
  exact (combine_card (m := 193478285) (p := 61) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve6_card)

/-- For exponents congruent to two modulo 420, the length must pass all
eight quadratic-residue tests. -/
theorem length_mem {n k N : ℕ} (hn : 2 ≤ n) (hd : 420 ∣ n-2) (hk : k ≤ N)
    (he : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-k)%11802175385 ∈ lengthResidues := by
  let localTest (p : ℕ) (hp : Nat.Prime p) (hp' : p-1 ∣ 420) :
      (N-k)%p ∈ residues p :=
    let : Fact p.Prime := ⟨hp⟩
    local_residue hn (hp'.trans hd) hk he
  have hs0 : (N-k)%5 ∈ sieve0 :=
    localTest 5 (by decide) (by decide)
  have hs1 : (N-k)%35 ∈ sieve1 :=
    combine_mem (m := 5) (p := 7) (by decide) (by decide) hs0
      (localTest 7 (by decide) (by decide))
  have hs2 : (N-k)%385 ∈ sieve2 :=
    combine_mem (m := 35) (p := 11) (by decide) (by decide) hs1
      (localTest 11 (by decide) (by decide))
  have hs3 : (N-k)%5005 ∈ sieve3 :=
    combine_mem (m := 385) (p := 13) (by decide) (by decide) hs2
      (localTest 13 (by decide) (by decide))
  have hs4 : (N-k)%145145 ∈ sieve4 :=
    combine_mem (m := 5005) (p := 29) (by decide) (by decide) hs3
      (localTest 29 (by decide) (by decide))
  have hs5 : (N-k)%4499495 ∈ sieve5 :=
    combine_mem (m := 145145) (p := 31) (by decide) (by decide) hs4
      (localTest 31 (by decide) (by decide))
  have hs6 : (N-k)%193478285 ∈ sieve6 :=
    combine_mem (m := 4499495) (p := 43) (by decide) (by decide) hs5
      (localTest 43 (by decide) (by decide))
  exact
    combine_mem (m := 193478285) (p := 61) (by decide) (by decide) hs6
      (localTest 61 (by decide) (by decide))


private def SquareTests (n k N : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → (p-1) ∣ n-2 →
    IsSquare (discriminant ((N-k : ℕ) : ZMod p))) ∧
  (420 ∣ n-2 → (N-k)%11802175385 ∈ lengthResidues)

private def QuadraticObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    SquareTests n k N

def H1 : Prop := QuadraticObstruction

theorem quadratic_sieve : H1 := by
  intro n k N hn _ hk _ he
  have hk' : k ≤ N := (mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
  constructor
  · intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    exact square_length (by omega) hd hk' he
  · intro hd
    exact length_mem (by omega) hd hk' he

def H2 : Prop :=
  QuadraticObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    SquareTests n k N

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
  refine ⟨main quadratic_sieve, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R17
