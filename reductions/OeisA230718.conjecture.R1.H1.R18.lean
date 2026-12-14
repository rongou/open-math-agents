import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Exclude the entire family of exponents with odd part seven, using
cyclic power sums at eight primes in a fixed exponent period. -/

-- Dyadic length restriction and the small initial cases: @damred,
-- https://github.com/lefttosolve2/open-math-agents/pull/259966.
namespace OMA.R_OeisA230718_conjecture_R1_H1_R18

open Finset Polynomial
open scoped BigOperators

private def oddSum (P : ℤ[X]) (s l : ℕ) : ℤ :=
  ∑ j ∈ range l, P.eval ((2*(s+j:ℕ)+1 : ℤ)^2)

private theorem oddSum_eq (P : ℤ[X]) (s l : ℕ) :
    oddSum P s l = ∑ j ∈ range l, P.eval ((2*(s+j:ℕ)+1 : ℤ)^2) := by
  simp [oddSum]

private theorem modEq_eval (P : ℤ[X]) {x y w : ℤ} (h : x ≡ y [ZMOD w]) :
    P.eval x ≡ P.eval y [ZMOD w] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact h.trans (Polynomial.sub_dvd_eval_sub y x P)

private theorem oddSum_dyadic (P : ℤ[X])
    (hP : P.eval 1 ≡ 1 [ZMOD 2]) (b s u : ℕ) :
    oddSum P s (2^b*u) ≡ (2^b*u : ℤ) [ZMOD 2^(b+1)] := by
  induction b generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, pow_one, oddSum_eq]
    have h : (∑ j ∈ range u, P.eval ((2*(s+j:ℕ)+1 : ℤ)^2)) ≡
        (∑ _j ∈ range u, (1:ℤ)) [ZMOD 2] := by
      apply Int.ModEq.sum
      intro j _
      apply (modEq_eval P ?_).trans hP
      rw [← one_pow (M := ℤ) 2]
      apply Int.ModEq.pow 2
      rw [Int.modEq_iff_dvd]
      exact ⟨-((s+j:ℕ):ℤ), by ring⟩
    simpa using h
  | succ b ih =>
    let L := (2:ℕ)^b*u
    let W := (2:ℤ)^(b+1)
    have hshift (j : ℕ) :
        P.eval ((2*(s+(L+j):ℕ)+1 : ℤ)^2) ≡
          P.eval ((2*(s+j:ℕ)+1 : ℤ)^2) [ZMOD 2^(b+1+1)] := by
      apply modEq_eval
      rw [Int.modEq_iff_dvd]
      let z := (2*(s+j:ℕ)+1 : ℤ)
      have hz : (2*(s+(L+j):ℕ)+1 : ℤ) = z+W*u := by
        dsimp [z,W,L]
        rw [pow_succ]
        ring
      rw [hz]
      change (2:ℤ)^(b+1+1) ∣ z^2-(z+W*u)^2
      have hw : (2:ℤ)^(b+1+1) = 2*W := by dsimp [W]; rw [pow_succ']
      have hw' : W = 2*(2:ℤ)^b := by dsimp [W]; rw [pow_succ']
      rw [hw]
      refine ⟨-z*u - (2:ℤ)^b*(u:ℤ)^2, ?_⟩
      nth_rw 1 [hw']
      ring
    have hh : (∑ j ∈ range L, P.eval ((2*(s+(L+j):ℕ)+1 : ℤ)^2)) ≡
        oddSum P s L [ZMOD 2^(b+1+1)] := by
      rw [oddSum_eq]
      exact Int.ModEq.sum (fun j _ => hshift j)
    have hdouble : 2*oddSum P s L ≡ 2*(L:ℤ) [ZMOD 2^(b+1+1)] := by
      have h := ih s
      change oddSum P s L ≡ (2^b*u : ℤ) [ZMOD W] at h
      rw [Int.modEq_iff_dvd] at h ⊢
      obtain ⟨w, hw⟩ := h
      refine ⟨w, ?_⟩
      have hL : (L:ℤ) = (2:ℤ)^b*u := by simp [L]
      rw [hL, pow_succ' (n := b+1)]
      change 2*((2:ℤ)^b*u) - 2*oddSum P s L = 2*W*w
      linarith
    have hlen : (2:ℕ)^(b+1)*u = L+L := by dsimp [L]; rw [pow_succ]; ring
    have hval : (2:ℤ)^(b+1)*u = 2*(L:ℤ) := by
      dsimp [L]
      rw [pow_succ]
      ring
    rw [hlen, hval, oddSum_eq, sum_range_add]
    have h := Int.ModEq.add (Int.ModEq.refl (oddSum P s L)) hh
    rw [← oddSum_eq]
    exact (by simpa only [two_mul] using h.trans (by simpa only [two_mul] using hdouble))

private def powerSum (n N k : ℕ) : ℤ := ∑ i ∈ Ico k N, ((i:ℤ)^n)

private def odds (n s l : ℕ) : ℤ := ∑ j ∈ range l, (2*(s+j:ℕ)+1 : ℤ)^n

private theorem odds_congr (n N k : ℕ) (_hn : 0 < n) (hkN : k ≤ N) (hN : Even N) :
    powerSum n N k ≡ odds n (k/2) (N/2-k/2) [ZMOD 2^n] := by
  let s := k/2
  let v := N/2-k/2
  have heN : N = 2*(s+v) := by
    have h := Nat.even_iff.mp hN
    have w := Nat.mod_add_div N 2
    dsimp [s,v]
    omega
  have odd_mem (i : ℕ) (hi : i ∈ Ico k N) (ho : Odd i) :
      ∃ j ∈ range v, i = 2*(s+j)+1 := by
    obtain ⟨hb,ht⟩ := mem_Ico.mp hi
    obtain ⟨w,hw⟩ := ho
    refine ⟨w-s, mem_range.mpr ?_, ?_⟩ <;> (dsimp [s,v] at *; omega)
  have heven : (∑ i ∈ (Ico k N).filter (fun i => ¬ Odd i), (i:ℤ)^n) ≡ 0 [ZMOD 2^n] := by
    rw [Int.modEq_zero_iff_dvd]
    apply Finset.dvd_sum
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [← Nat.not_even_iff_odd, not_not] at he
    obtain ⟨w,hw⟩ := he
    have hh : (i:ℤ) = 2*w := by exact_mod_cast (show i=2*w by omega)
    rw [hh,mul_pow]
    exact dvd_mul_right _ _
  have hodd : (∑ i ∈ (Ico k N).filter Odd, (i:ℤ)^n) = odds n s v := by
    unfold odds
    symm
    apply Finset.sum_bij (fun j _ => 2*(s+j)+1)
    · intro j hj
      have h := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,⟨s+j,by ring⟩⟩
      · dsimp [s]; omega
      · omega
    · intros
      omega
    · rintro i hi
      have h := mem_filter.mp hi
      obtain ⟨j,hj,hij⟩ := odd_mem i h.1 h.2
      exact ⟨j,hj,hij.symm⟩
    · intro j _
      push_cast
      rfl
  unfold powerSum
  rw [← sum_filter_add_sum_filter_not (Ico k N) Odd (fun i => (i:ℤ)^n), hodd]
  simpa only [add_zero] using (Int.ModEq.refl (odds n s v)).add heven


private theorem odd_block_dvd_iff (P : ℤ[X]) (hP : P.eval 1 ≡ 1 [ZMOD 2])
    (s L d : ℕ) : (2:ℤ)^d ∣ oddSum P s L ↔ (2:ℕ)^d ∣ L := by
  by_cases hL : L = 0
  · subst L
    simp [oddSum]
  obtain ⟨b,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hL
  have hc := oddSum_dyadic P hP b s v
  have general {t : ℕ} (ht : t ≤ b+1) :
      (2:ℤ)^t ∣ oddSum P s (2^b*v) ↔ (2:ℕ)^t ∣ 2^b*v := by
    have h := hc.of_dvd (pow_dvd_pow (2:ℤ) ht)
    have hcast : ((2:ℤ)^b*v) = ((2^b*v : ℕ):ℤ) := by norm_cast
    rw [hcast] at h
    constructor
    · intro hd
      have hh := Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
      exact_mod_cast hh
    · intro hd
      have hh : (2:ℤ)^t ∣ ((2^b*v : ℕ):ℤ) := by exact_mod_cast hd
      exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr hh))
  by_cases ht : d ≤ b+1
  · exact general ht
  have hnot : ¬ (2:ℕ)^(b+1) ∣ 2^b*v := by
    intro hd
    rw [pow_succ] at hd
    have htwo : 2 ∣ v := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (2:ℕ)^b) hd
    exact (Nat.not_even_iff_odd.mpr hv) (even_iff_two_dvd.mpr htwo)
  constructor
  · intro hd
    exact (hnot ((general le_rfl).mp ((pow_dvd_pow _ (by omega : b+1 ≤ d)).trans hd))).elim
  · intro hd
    exact (hnot ((pow_dvd_pow _ (by omega : b+1 ≤ d)).trans hd)).elim

private theorem lt_pow_two_gap (n : ℕ) (hn : 5 ≤ n) : n < 2^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2 = (n-2)+1 by omega, pow_succ]
    omega

private theorem val_bound {n : ℕ} (hn : 5 ≤ n) : padicValNat 2 n < n-2 := by
  by_contra! h
  have hd : 2^(n-2) ∣ n := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mpr h
  exact (not_le_of_gt (lt_pow_two_gap n hn)) (Nat.le_of_dvd (by omega) hd)

private theorem mod_power_bound {n : ℕ} (hn : 4 ≤ n) : padicValNat 2 n + 2 ≤ n := by
  by_cases h : n = 4
  · subst n
    rw [show (4:ℕ) = 2^2 by decide, padicValNat.pow, padicValNat_self]
    decide
  · have := val_bound (show 5 ≤ n by omega)
    omega

private theorem val_ne_zero {n : ℕ} (hn : 0 < n) (he : Even n) : 1 ≤ padicValNat 2 n := by
  apply (padicValNat_dvd_iff_le hn.ne').mp
  simpa using he.two_dvd

private theorem pow_dyadic (x : ℕ) {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    x^n ≡ x % 2 [MOD 2^(padicValNat 2 n+2)] := by
  let M := 2^(padicValNat 2 n+2)
  change x^n ≡ x%2 [MOD M]
  rcases Nat.mod_two_eq_zero_or_one x with hz | ho
  · rw [hz, Nat.modEq_zero_iff_dvd]
    exact (pow_dvd_pow 2 (mod_power_bound hn)).trans
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hz) n)
  · rw [ho]
    by_cases h1 : x ≤ 1
    · have hxe : x = 1 := by omega
      simp [hxe, Nat.ModEq]
    have hx : ¬ 2 ∣ x := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    have hxp : 1 < x^n := by
      simpa using Nat.pow_lt_pow_left (by omega : 1 < x) (by omega : n ≠ 0)
    have hdiv : M ∣ x^n-1 := (padicValNat_dvd_iff_le (by omega : x^n-1 ≠ 0)).mpr
      (padicValNat.pow_two_sub_one_ge (by omega) hx (by omega) he)
    exact ((Nat.modEq_iff_dvd' hxp.le).mpr hdiv).symm

private theorem count_odds (N : ℕ) : ∑ i ∈ range N, i%2 = N/2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; omega

/-- The number of odd bases in the suffix obeys a congruence whose
modulus grows with the 2-adic valuation of the exponent. -/
theorem length_congruence {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    N/2-k/2 ≡ N%2 [MOD 2^(padicValNat 2 n+2)] := by
  let M := 2^(padicValNat 2 n+2)
  have hc : ∑ i ∈ Ico k N, i%2 = N/2-k/2 := by
    have h := Finset.sum_range_add (fun i : ℕ => i%2) k (N-k)
    rw [Nat.add_sub_of_le hk, count_odds, count_odds] at h
    rw [sum_Ico_eq_sum_range]
    change N/2 = k/2 + ∑ x ∈ range (N-k), (k+x)%2 at h
    change (∑ x ∈ range (N-k), (k+x)%2) = N/2-k/2
    omega
  have hsum : (∑ i ∈ Ico k N, i^n) ≡ (∑ i ∈ Ico k N, i%2) [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    apply sum_congr rfl
    intro i _
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr (pow_dyadic i hn he)
  rw [hs, hc] at hsum
  exact hsum.symm.trans (pow_dyadic N hn he)

private theorem three_term_endpoint_bound {n N : ℕ} (hn : 0 < n) (hd : 14 ∣ n) (hN : 0 < N)
    (hs : (N-1)^n+(N-2)^n+(N-3)^n ≤ N^n) : N < 2*n := by
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*14 := by omega
  by_contra! h
  have hrN : 28*(r+1) ≤ N := by omega
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb (d : ℕ) (hd : d ≤ 4) : (28-d)*V ≤ 28*(N-d)^(r+1) := by
    have hc := OMA.R_OeisA230718_conjecture_R1.power_drop N d r
    change V ≤ (N-d)^(r+1) + (r+1)*d*N^r at hc
    have hw := Nat.mul_le_mul_right (d*N^r) hrN
    have hsub : 28-d+d = 28 := by omega
    nlinarith only [hc, hw, heq, hsub, congrArg (· * V) hsub,
      congrArg (d * ·) heq]
  have h₁ := Nat.pow_le_pow_left (hb 1 (by decide)) 14
  have h₂ := Nat.pow_le_pow_left (hb 2 (by decide)) 14
  have h₃ := Nat.pow_le_pow_left (hb 3 (by decide)) 14
  simp only [mul_pow] at h₁ h₂ h₃
  norm_num only [Nat.reduceSub, Nat.reducePow] at h₁ h₂ h₃
  simp only [hn', pow_mul] at hs
  change ((N-1)^(r+1))^14 + ((N-2)^(r+1))^14 + ((N-3)^(r+1))^14 ≤ V^14 at hs
  have hV : 0 < V^14 := pow_pos (pow_pos hN _) _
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

private theorem two_terms_eq {n k N : ℕ} (hk : k+2 = N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : (N-1)^n+(N-2)^n = N^n := by
  rw [sum_Ico_eq_sum_range,show N-k=2 by omega, show (2:ℕ)=1+1 by decide,
    sum_range_succ,sum_range_one,show k+1=N-1 by omega,show k+0=N-2 by omega,add_comm] at hs
  exact hs

private theorem at_least_three_of_four_dvd {n k N : ℕ} (hN : 3 ≤ N) (hk : k+2 ≤ N)
    (hd : 4 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : k+3 ≤ N := by
  by_contra! ht
  have he := two_terms_eq (by omega : k+2 = N) hs
  obtain ⟨m,hm⟩ := hd
  have hn : n=m*4 := by omega
  simp only [hn,pow_mul] at he
  exact fermatLastTheoremFour _ _ _ (pow_ne_zero _ (by omega))
    (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)) he

private theorem three_mul_lt_two_pow (n : ℕ) (hn : 4 ≤ n) : 3*n < 2*(2:ℕ)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem odd_endpoint_even_exponent {n k N : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hN : 3 ≤ N) (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : Odd N := by
  by_contra! hodd
  have heN : Even N := by rwa [← Nat.not_even_iff_odd,not_not] at hodd
  have hb := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hp
  have hd : (2:ℕ)^n ∣ (∑ i ∈ Ico k N, i^n) := by
    rw [hs]
    exact pow_dvd_pow_of_dvd heN.two_dvd n
  have hdZ : (2:ℤ)^n ∣ powerSum n N k := by unfold powerSum; exact_mod_cast hd
  have hh := odds_congr n N k (by omega) (by omega) heN
  have hdiv := Int.modEq_zero_iff_dvd.mp (hh.symm.trans (Int.modEq_zero_iff_dvd.mpr hdZ))
  obtain ⟨i,hi⟩ := he
  let P : ℤ[X] := X^i
  have hP : P.eval 1 ≡ 1 [ZMOD 2] := by simp [P]
  have hv : odds n (k/2) (N/2-k/2) = oddSum P (k/2) (N/2-k/2) := by
    unfold odds oddSum
    apply sum_congr rfl
    intro j _
    rw [show n=2*i by omega,pow_mul]
    simp [P,eval_pow]
  rw [hv] at hdiv
  have hcnt := (odd_block_dvd_iff P hP (k/2) (N/2-k/2) n).mp hdiv
  have hlo := Nat.le_of_dvd (show 0 < N/2-k/2 by omega) hcnt
  have htop := three_mul_lt_two_pow n hn
  omega

private theorem zmod_three_pow {n : ℕ} (hn : 0 < n) (he : Even n) (x : ZMod 3) :
    x^n = x^2 := by
  obtain ⟨q,hq⟩ := he
  have hq0 : q ≠ 0 := by omega
  rw [show n = 2*q by omega, pow_mul]
  fin_cases x
  · change ((0:ZMod 3)^2)^q = (0:ZMod 3)^2
    simp [zero_pow hq0]
  · change ((1:ZMod 3)^2)^q = (1:ZMod 3)^2
    simp
  · change ((2:ZMod 3)^2)^q = (2:ZMod 3)^2
    rw [show (2:ZMod 3)^2 = 1 by decide, one_pow]

private theorem no_three {n k : ℕ} (hn : 0 < n) (he : Even n)
    (hs : k^n+(k+1)^n+(k+2)^n = (k+3)^n) : False := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) hs
  push_cast at h
  simp only [zmod_three_pow hn he] at h
  generalize (k : ZMod 3) = x at h
  fin_cases x <;> contradiction

private theorem no_two_even {n N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hbound : N ≤ 3*n) (hs : (N-2)^n+(N-1)^n = N^n) : False := by
  by_cases h4 : n = 4
  · subst n
    have h12 : N ≤ 12 := by omega
    interval_cases N <;> norm_num at hs
  have hn5 : 5 ≤ n := by omega
  let M := 2^(padicValNat 2 n+2)
  have hm8 : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3 ≤ padicValNat 2 n+2 by have := val_ne_zero (show 0 < n by omega) he; omega)
  have hS : ∑ i ∈ Ico (N-2) N, i^n = N^n := by
    rw [sum_Ico_eq_sum_range, show N-(N-2) = 2 by omega,
      show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one, add_zero,
      show N-2+1 = N-1 by omega]
    exact hs
  have hc := length_congruence hn he (by omega : N-2 ≤ N) hS
  have hc' : (1:ℕ) ≡ N%2 [MOD M] := by
    simpa only [show N/2-(N-2)/2 = 1 by omega] using hc
  have ho : N%2 = 1 := (hc'.eq_of_lt_of_lt (by omega) (by omega)).symm
  have htwo : 2 ∣ N-(N-2) := by rw [show N-(N-2) = 2 by omega]
  have hx : ¬ 2 ∣ N := by intro h; have := Nat.mod_eq_zero_of_dvd h; omega
  have hv := padicValNat.pow_two_sub_pow (show N-2 < N by omega) htwo hx
    (by omega : n ≠ 0) he
  have hd : N^n-(N-2)^n = (N-1)^n := by omega
  have hp : N + (N-2) = 2*(N-1) := by omega
  rw [hd, hp, show N-(N-2) = 2 by omega,
    padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by omega : N-1 ≠ 0),
    padicValNat.pow (N-1) n] at hv
  have hval2 : padicValNat 2 2 = 1 := padicValNat_self
  rw [hval2] at hv
  have hV : 1 ≤ padicValNat 2 (N-1) := by
    apply (padicValNat_dvd_iff_le (by omega : N-1 ≠ 0)).mp
    simpa using (Nat.dvd_of_mod_eq_zero (by omega : (N-1)%2 = 0))
  have hlt := val_bound hn5
  have hh : n-1 ≤ (n-1)*padicValNat 2 (N-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (n-1) hV
  nlinarith only [hv, hlt, hh, show n-1+1 = n by omega, show n-2+2 = n by omega]


private theorem seven_lengths {n k N v : ℕ} (hv : 0 < v) (hn : n = 7*2^v)
    (hN : 3 ≤ N) (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    N-k = 8*2^v+2 ∨ N-k = 8*2^v+3 := by
  let t := (2:ℕ)^v
  change n = 7*t at hn
  have ht : 2 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ v by omega)
  have he : Even n := by
    rw [even_iff_two_dvd,hn]
    exact dvd_mul_of_dvd_right (show 2 ∣ t from pow_dvd_pow 2 (show 1 ≤ v by omega)) 7
  have ho := odd_endpoint_even_exponent (by omega) he hN hk hp hs
  have hodd := Nat.odd_iff.mp ho
  have hk4 : k+4 ≤ N := by
    by_contra! hshort
    have hu : N-k = 2 ∨ N-k = 3 := by omega
    rcases hu with hu|hu
    · have hbn := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hp
      have hh := two_terms_eq (by omega : k+2 = N) hs
      exact no_two_even (by omega) he hN hbn (by simpa only [add_comm] using hh)
    · apply no_three (by omega : 0 < n) he (k := k)
      rw [sum_Ico_eq_sum_range,hu,show (3:ℕ)=2+1 by decide,sum_range_succ,
        show (2:ℕ)=1+1 by decide,sum_range_succ,sum_range_one,add_zero] at hs
      rwa [show k+3=N by omega]
  have hk3 : k+3 ≤ N := by omega
  have h14 : 14 ∣ n := by
    rw [hn]
    change 7*2^1 ∣ 7*2^v
    exact Nat.mul_dvd_mul_left 7 (pow_dvd_pow 2 (by omega))
  have htop := three_term_endpoint_bound (by omega) h14 (by omega : 0 < N) (three_terms_fit hk3 hs)
  have hval : padicValNat 2 n = v := by
    rw [hn, padicValNat.mul (by decide : (7:ℕ) ≠ 0) (by dsimp [t]; positivity),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ (7:ℕ))]
    simp [t]
  have hcnt := length_congruence (by omega) he (by omega : k ≤ N) hs
  rw [hval,hodd,pow_add] at hcnt
  change N/2-k/2 ≡ 1 [MOD t*4] at hcnt
  have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ N/2-k/2 by omega)).mp hcnt.symm
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq; omega
    have hw := Nat.mul_le_mul_left (t*4) (show 2 ≤ q by omega)
    rw [← hq] at hw
    omega
  rw [hq1,mul_one] at hq
  change N-k = 8*t+2 ∨ N-k = 8*t+3
  omega

private theorem small14 :
    ∀ N : Fin 28, ∀ L : Fin 2, 18+L.val ≤ N.val →
      ¬ (∑ i ∈ Ico (N.val-(18+L.val)) N.val, i^14) ≡ N.val^14 [MOD 7] := by
  decide +kernel

private theorem small28 :
    ∀ N : Fin 56, ∀ L : Fin 2, 34+L.val ≤ N.val →
      ¬ (∑ i ∈ Ico (N.val-(34+L.val)) N.val, i^28) ≡ N.val^28 [MOD 5] := by
  decide +kernel

private theorem small56 :
    ∀ N : Fin 112, ∀ L : Fin 2, 66+L.val ≤ N.val →
      ¬ (∑ i ∈ Ico (N.val-(66+L.val)) N.val, i^56) ≡ N.val^56 [MOD 5] := by
  decide +kernel

private theorem no_seven_small {n k N v : ℕ} (hv : 0 < v) (hv4 : v < 4)
    (hn : n = 7*2^v) (hN : 3 ≤ N) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  have HL := seven_lengths hv hn hN hk hp hs
  have h14 : 14 ∣ n := by
    rw [hn]
    change 7*2^1 ∣ 7*2^v
    exact Nat.mul_dvd_mul_left 7 (pow_dvd_pow 2 (by omega))
  have hk3 : k+3 ≤ N := by
    have ht : (2:ℕ) ≤ 2^v := by simpa using
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ v by omega))
    omega
  have hn0 : 0 < n := by rw [hn]; positivity
  have hu := three_term_endpoint_bound hn0 h14 (by omega : 0 < N) (three_terms_fit hk3 hs)
  interval_cases v
  · have hn' : n=14 := by simpa using hn
    rw [hn'] at hs hu
    norm_num at HL hu
    have hh : k = N-(18+(N-k-18)) := by omega
    have hl : N-k-18 < 2 := by omega
    have hL : 18+(N-k-18) ≤ N := by omega
    rw [hh] at hs
    exact small14 ⟨N,hu⟩ ⟨N-k-18,hl⟩ hL (by simp only [hs, Nat.ModEq.refl])
  · have hn' : n=28 := by simpa using hn
    rw [hn'] at hs hu
    norm_num at HL hu
    have hh : k = N-(34+(N-k-34)) := by omega
    have hl : N-k-34 < 2 := by omega
    have hL : 34+(N-k-34) ≤ N := by omega
    rw [hh] at hs
    exact small28 ⟨N,hu⟩ ⟨N-k-34,hl⟩ hL (by simp only [hs, Nat.ModEq.refl])
  · have hn' : n=56 := by simpa using hn
    rw [hn'] at hs hu
    norm_num at HL hu
    have hh : k = N-(66+(N-k-66)) := by omega
    have hl : N-k-66 < 2 := by omega
    have hL : 66+(N-k-66) ≤ N := by omega
    rw [hh] at hs
    exact small56 ⟨N,hu⟩ ⟨N-k-66,hl⟩ hL (by simp only [hs, Nat.ModEq.refl])

private def window (p e x l : ℕ) : ZMod p :=
  ∑ i ∈ range l, ((x+i : ℕ) : ZMod p)^e

private theorem window_add (p e x l m : ℕ) :
    window p e x (l+m) = window p e x l + window p e (x+l) m := by
  simp only [window, sum_range_add, add_assoc]

private theorem window_step (p e x l : ℕ) :
    window p e (x+1) l =
      window p e x l - (x : ZMod p)^e + ((x+l : ℕ) : ZMod p)^e := by
  have ha := window_add p e x 1 l
  have hb := window_add p e x l 1
  rw [Nat.add_comm 1 l] at ha
  simp only [window, sum_range_one, add_zero] at ha hb
  unfold window
  linear_combination hb - ha

private theorem window_block {p e : ℕ} [Fact p.Prime] (he : e < p-1) (x : ℕ) :
    window p e x p = 0 := by
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  induction x with
  | zero =>
      have hz := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) e
        (by simpa only [ZMod.card] using he)
      simp only [window, zero_add]
      rw [← Fin.sum_univ_eq_sum_range]
      have h := Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun z : ZMod p => z^e)
      rw [← hz, ← h]
      apply sum_congr rfl
      intro i _
      congr 1
      have hh := ZMod.natCast_zmod_val ((ZMod.finEquiv p) i)
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      exact hh
  | succ x ih =>
      rw [window_step, Nat.cast_add, ZMod.natCast_self, add_zero, sub_add_cancel, ih]

private theorem window_mod_length {p e : ℕ} [Fact p.Prime] (he : e < p-1) (x l : ℕ) :
    window p e x l = window p e x (l%p) := by
  have hz (y q : ℕ) : window p e y (p*q) = 0 := by
    induction q with
    | zero => simp [window]
    | succ q ih => rw [Nat.mul_succ, window_add, ih, window_block he, add_zero]
  have h := window_add p e x (l%p) (p*(l/p))
  rw [Nat.mod_add_div, hz, add_zero] at h
  exact h

private theorem zmod_pow_reduce {p n e : ℕ} [Fact p.Prime]
    (he : 0 < e) (hr : n%(p-1) = e) (x : ZMod p) : x^n = x^e := by
  have hn : n ≠ 0 := by intro hf; simp [hf] at hr; omega
  by_cases hx : x = 0
  · simp [hx, zero_pow hn, zero_pow he.ne']
  · have hn' := Nat.mod_add_div n (p-1)
    rw [hr] at hn'
    rw [← hn', pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

private theorem endpoint_window {p e n k N l : ℕ} [Fact p.Prime]
    (he : 0 < e) (hel : e < p-1) (hen : n%(p-1)=e) (hk : k ≤ N)
    (hl : (N-k)%p=l) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∃ x : ℕ, x < p ∧ window p e x l = ((x+l : ℕ) : ZMod p)^e := by
  have hp : p.Prime := Fact.out
  have h := congrArg (fun s : ℕ => (s : ZMod p)) hs
  rw [sum_Ico_eq_sum_range] at h
  push_cast at h
  simp only [zmod_pow_reduce he hen] at h
  have h' : window p e k (N-k) = (N : ZMod p)^e := by simpa [window] using h
  rw [window_mod_length hel, hl] at h'
  refine ⟨k%p,Nat.mod_lt _ hp.pos,?_⟩
  have hc : ((k%p : ℕ) : ZMod p) = (k : ZMod p) := ZMod.natCast_mod _ _
  have hl' : (l : ZMod p) = ((N-k : ℕ) : ZMod p) := by rw [← hl, ZMod.natCast_mod]
  have hn' : (k : ZMod p) + (l : ZMod p) = (N : ZMod p) := by rw [hl', ← Nat.cast_add, Nat.add_sub_of_le hk]
  simpa only [window, Nat.cast_add, hc, hn'] using h'

private theorem phase_congruence (m T v r : ℕ) (_hT : 0 < T) (hv : 3 ≤ v)
    (hr : r = (v-3)%T) (h : 2^(3+T) ≡ 2^3 [MOD m]) :
    2^v ≡ 2^(3+r) [MOD m] := by
  have hmul (q : ℕ) : 2^(3+T*q) ≡ 2^3 [MOD m] := by
    induction q with
    | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
    | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
        have hh := ih.mul_right (2^T)
        exact hh.trans (by simpa only [pow_add] using h)
  have hvr : v = 3+T*((v-3)/T)+r := by
    have hh := Nat.mod_add_div (v-3) T
    omega
  conv_lhs => rw [hvr,pow_add]
  rw [pow_add 2 3 r]
  exact (hmul _).mul_right _

private def phaseExp (p r : ℕ) : ℕ := (7*2^(3+r))%(p-1)
private def phaseLen (p r d : ℕ) : ℕ := (8*2^(3+r)+d+2)%p

private def avoid (p e l : ℕ) : ℕ → ℕ → ZMod p → Bool
  | 0, _, _ => true
  | t+1, x, w =>
      let y : ZMod p := ((x+l : ℕ) : ZMod p)^e
      if w = y then false
      else avoid p e l t (x+1) (w - (x : ZMod p)^e + y)

private theorem avoid_spec {p e l t x : ℕ}
    (h : avoid p e l t x (window p e x l) = true) {j : ℕ} (hj : j < t) :
    window p e (x+j) l ≠ ((x+j+l : ℕ) : ZMod p)^e := by
  induction t generalizing x j with
  | zero => omega
  | succ t ih =>
      simp only [avoid] at h
      split at h
      · contradiction
      · rename_i hne
        cases j with
        | zero => simpa only [add_zero] using hne
        | succ j =>
            rw [← window_step] at h
            rw [show x+j.succ = x+1+j by omega]
            exact ih h (show j < t by omega)

private def rejects (p r d : ℕ) : Prop :=
  let e := phaseExp p r
  let l := phaseLen p r d
  0 < e ∧ avoid p e l p 0 (window p e 0 l) = true

private instance decRejects (p r d : ℕ) : Decidable (rejects p r d) := by
  unfold rejects
  infer_instance

private theorem phase_excluded {p T v r d n k N : ℕ} [Fact p.Prime]
    (hv : 3 ≤ v) (hn : n = 7*2^v) (hk : k ≤ N) (hlen : N-k = 8*2^v+d+2)
    (hT : 0 < T) (hr : r = (v-3)%T)
    (hpow : 2^(3+T) ≡ 2^3 [MOD p*(p-1)])
    (htest : rejects p r d) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  have hp : p.Prime := Fact.out
  have hper := phase_congruence _ T v r hT hv hr hpow
  have heq : n%(p-1) = phaseExp p r := by
    rw [hn, phaseExp]
    exact ((hper.of_dvd (dvd_mul_left (p-1) p)).mul_left 7)
  have hL : (N-k)%p = phaseLen p r d := by
    rw [hlen, phaseLen]
    exact (((hper.of_dvd (dvd_mul_right p (p-1))).mul_left 8).add_right d).add_right 2
  obtain ⟨he,havo⟩ := htest
  have hel : phaseExp p r < p-1 := Nat.mod_lt _ (by have := hp.two_le; omega)
  obtain ⟨x,hx,hxx⟩ := endpoint_window he hel heq hk hL hs
  have hh := avoid_spec havo hx
  simp only [zero_add] at hh
  exact hh hxx

private def bad7 : List ℕ := [1, 3, 8, 9]

private theorem cert7 :
    ∀ r : Fin 6, ∀ d : Fin 2, 2*r.val+d.val ∈ bad7 → rejects 7 r.val d.val := by
  decide +kernel

private def bad13 : List ℕ := [4, 7, 10, 11, 12, 18, 19, 22, 23]

private theorem cert13 :
    ∀ r : Fin 12, ∀ d : Fin 2, 2*r.val+d.val ∈ bad13 → rejects 13 r.val d.val := by
  decide +kernel

private def bad19 : List ℕ := [2, 4, 14, 18, 24, 28, 30]

private theorem cert19 :
    ∀ r : Fin 18, ∀ d : Fin 2, 2*r.val+d.val ∈ bad19 → rejects 19 r.val d.val := by
  decide +kernel

private def bad73 : List ℕ := [0, 6, 12, 26]

private theorem cert73 :
    ∀ r : Fin 18, ∀ d : Fin 2, 2*r.val+d.val ∈ bad73 → rejects 73 r.val d.val := by
  decide +kernel

private def bad41 : List ℕ := [1, 5, 16, 24, 33]

private theorem cert41 :
    ∀ r : Fin 20, ∀ d : Fin 2, 2*r.val+d.val ∈ bad41 → rejects 41 r.val d.val := by
  decide +kernel

private def bad43 : List ℕ := [16, 41, 53, 64, 76]

private theorem cert43 :
    ∀ r : Fin 42, ∀ d : Fin 2, 2*r.val+d.val ∈ bad43 → rejects 43 r.val d.val := by
  decide +kernel

private def bad127 : List ℕ := [4, 5, 17, 29, 52, 65, 77]

private theorem cert127 :
    ∀ r : Fin 42, ∀ d : Fin 2, 2*r.val+d.val ∈ bad127 → rejects 127 r.val d.val := by
  decide +kernel

private def bad151 : List ℕ := [40, 88, 112]

private theorem cert151 :
    ∀ r : Fin 60, ∀ d : Fin 2, 2*r.val+d.val ∈ bad151 → rejects 151 r.val d.val := by
  decide +kernel

/-- Each phase and length offset is rejected by one of the local tables. -/
private def covered (a d : ℕ) : Prop :=
  2*(a%6)+d ∈ bad7 ∨
  2*(a%12)+d ∈ bad13 ∨
  2*(a%18)+d ∈ bad19 ∨
  2*(a%18)+d ∈ bad73 ∨
  2*(a%20)+d ∈ bad41 ∨
  2*(a%42)+d ∈ bad43 ∨
  2*(a%42)+d ∈ bad127 ∨
  2*(a%60)+d ∈ bad151

private instance decCovered (a d : ℕ) : Decidable (covered a d) := by
  unfold covered
  infer_instance

private theorem covers_period :
    ∀ q : Fin 21, ∀ r : Fin 60, ∀ d : Fin 2, covered (60*q.val+r.val) d.val := by
  intro q
  fin_cases q <;> decide +kernel

private theorem covered_all (v : ℕ) (d : Fin 2) : covered (v-3) d.val := by
  let a := (v-3)%1260
  have ha : a < 1260 := Nat.mod_lt _ (by decide)
  have he : 60*(a/60)+a%60 = a := by
    simpa [Nat.add_comm] using Nat.mod_add_div a 60
  have h := covers_period ⟨a/60,by omega⟩ ⟨a%60,Nat.mod_lt _ (by decide)⟩ d
  change covered (60*(a/60)+a%60) d.val at h
  rw [he] at h
  unfold covered at h ⊢
  have h6 : a%6 = (v-3)%6 := Nat.mod_mod_of_dvd _ (by decide)
  have h12 : a%12 = (v-3)%12 := Nat.mod_mod_of_dvd _ (by decide)
  have h18 : a%18 = (v-3)%18 := Nat.mod_mod_of_dvd _ (by decide)
  have h20 : a%20 = (v-3)%20 := Nat.mod_mod_of_dvd _ (by decide)
  have h42 : a%42 = (v-3)%42 := Nat.mod_mod_of_dvd _ (by decide)
  have h60 : a%60 = (v-3)%60 := Nat.mod_mod_of_dvd _ (by decide)
  simpa only [h6, h12, h18, h20, h42, h60] using h

private theorem cert_exponent_seven :
    ∀ N : Fin 22, ∀ k : Fin 21, 1 ≤ k.val → k.val+2 ≤ N.val →
      (∑ i ∈ Ico k.val N.val, i^7) ≠ N.val^7 := by
  decide +kernel

/-- No witness has an exponent of the form 7 times a power of two,
including the odd exponent 7 itself. -/
theorem no_seven {n k N v : ℕ} (hn : n = 7*2^v) (hN : 3 ≤ N) (hk0 : 1 ≤ k)
    (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v = 0
  · have hn' : n=7 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    have hu := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by decide : 0 < 7)
      (by omega : 0 < N) hp
    exact cert_exponent_seven ⟨N,by omega⟩ ⟨k,by omega⟩ hk0 hk hs
  have hv : 0 < v := by omega
  by_cases hv3 : v < 3
  · exact no_seven_small hv (by omega) hn hN hk hp hs
  have hl := seven_lengths hv hn hN hk hp hs
  have gate (d : Fin 2) (hlen : N-k = 8*2^v+d.val+2) : False := by
    have hc := covered_all v d
    unfold covered at hc
    rcases hc with h7 | h13 | h19 | h73 | h41 | h43 | h127 | h151
    · let : Fact (Nat.Prime 7) := ⟨by decide⟩
      exact phase_excluded (p := 7) (T := 6) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert7 ⟨(v-3)%6,Nat.mod_lt _ (by decide)⟩ d h7) hs
    · let : Fact (Nat.Prime 13) := ⟨by decide⟩
      exact phase_excluded (p := 13) (T := 12) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert13 ⟨(v-3)%12,Nat.mod_lt _ (by decide)⟩ d h13) hs
    · let : Fact (Nat.Prime 19) := ⟨by decide⟩
      exact phase_excluded (p := 19) (T := 18) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert19 ⟨(v-3)%18,Nat.mod_lt _ (by decide)⟩ d h19) hs
    · let : Fact (Nat.Prime 73) := ⟨by decide⟩
      exact phase_excluded (p := 73) (T := 18) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert73 ⟨(v-3)%18,Nat.mod_lt _ (by decide)⟩ d h73) hs
    · let : Fact (Nat.Prime 41) := ⟨by decide⟩
      exact phase_excluded (p := 41) (T := 20) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert41 ⟨(v-3)%20,Nat.mod_lt _ (by decide)⟩ d h41) hs
    · let : Fact (Nat.Prime 43) := ⟨by decide⟩
      exact phase_excluded (p := 43) (T := 42) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert43 ⟨(v-3)%42,Nat.mod_lt _ (by decide)⟩ d h43) hs
    · let : Fact (Nat.Prime 127) := ⟨by decide⟩
      exact phase_excluded (p := 127) (T := 42) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert127 ⟨(v-3)%42,Nat.mod_lt _ (by decide)⟩ d h127) hs
    · let : Fact (Nat.Prime 151) := ⟨by decide⟩
      exact phase_excluded (p := 151) (T := 60) (by omega) hn (by omega) hlen
        (by decide) rfl (by decide +kernel)
        (cert151 ⟨(v-3)%60,Nat.mod_lt _ (by decide)⟩ d h151) hs
  rcases hl with hl | hl
  · exact gate ⟨0,by decide⟩ (by simpa using hl)
  · exact gate ⟨1,by decide⟩ (by simpa using hl)


private def SevenObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    ∀ v : ℕ, n ≠ 7*2^v

def H1 : Prop := SevenObstruction

theorem seven_obstruction : H1 := by
  intro n k N _ hN hk hp hs v hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact no_seven hn hN hl (by omega) hp hs

def H2 : Prop :=
  SevenObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (∀ v : ℕ, n ≠ 7*2^v)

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
  refine ⟨main seven_obstruction, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R18
