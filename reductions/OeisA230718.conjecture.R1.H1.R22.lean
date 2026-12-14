import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Cyclic modular certificates exclude every exponent whose odd part is
odd and between 27 and 43, inclusive. -/

-- Dyadic length and cyclic-window arguments adapted from @damred,
-- https://github.com/lefttosolve2/open-math-agents/pull/260131.

namespace OMA.R_OeisA230718_conjecture_R1_H1_R22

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

private theorem three_term_endpoint_bound {n N : ℕ} (hn : 0 < n) (hd : 4 ∣ n) (hN : 0 < N)
    (hs : (N-1)^n+(N-2)^n+(N-3)^n ≤ N^n) : N < 2*n := by
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*4 := by omega
  by_contra! h
  have hrN : 8*(r+1) ≤ N := by omega
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb (d : ℕ) (hd : d ≤ 4) : (8-d)*V ≤ 8*(N-d)^(r+1) := by
    have hc := OMA.R_OeisA230718_conjecture_R1.power_drop N d r
    change V ≤ (N-d)^(r+1) + (r+1)*d*N^r at hc
    have hw := Nat.mul_le_mul_right (d*N^r) hrN
    have hsub : 8-d+d = 8 := by omega
    nlinarith only [hc, hw, heq, hsub, congrArg (· * V) hsub,
      congrArg (d * ·) heq]
  have h₁ := Nat.pow_le_pow_left (hb 1 (by decide)) 4
  have h₂ := Nat.pow_le_pow_left (hb 2 (by decide)) 4
  have h₃ := Nat.pow_le_pow_left (hb 3 (by decide)) 4
  simp only [mul_pow] at h₁ h₂ h₃
  norm_num only [Nat.reduceSub, Nat.reducePow] at h₁ h₂ h₃
  simp only [hn', pow_mul] at hs
  change ((N-1)^(r+1))^4 + ((N-2)^(r+1))^4 + ((N-3)^(r+1))^4 ≤ V^4 at hs
  have hV : 0 < V^4 := pow_pos (pow_pos hN _) _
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

private theorem phase_congruence (m T v r : ℕ) (_hT : 0 < T) (hv : 5 ≤ v)
    (hr : r = (v-5)%T) (h : 2^(5+T) ≡ 2^5 [MOD m]) :
    2^v ≡ 2^(5+r) [MOD m] := by
  have hmul (q : ℕ) : 2^(5+T*q) ≡ 2^5 [MOD m] := by
    induction q with
    | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
    | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
        have hh := ih.mul_right (2^T)
        exact hh.trans (by simpa only [pow_add] using h)
  have hvr : v = 5+T*((v-5)/T)+r := by
    have hh := Nat.mod_add_div (v-5) T
    omega
  conv_lhs => rw [hvr,pow_add]
  rw [pow_add 2 5 r]
  exact (hmul _).mul_right _

private theorem length_options {m n k N v : ℕ} (hm : 9 ≤ m) (hmo : Odd m)
    (hv : 0 < v) (hn : n = m*2^v)
    (hN : 3 ≤ N) (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∃ q d : ℕ, 0 < q ∧ d < 2 ∧ q ≤ ((if v=1 then 3 else 2)*m-1)/8 ∧
      N-k = 8*2^v*q+d+2 := by
  let t := (2:ℕ)^v
  change n = m*t at hn
  have ht : 2 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ v by omega)
  have hn4 : 4 ≤ n := by nlinarith only [hn,hm,ht]
  have he : Even n := by
    rw [even_iff_two_dvd,hn]
    exact dvd_mul_of_dvd_right (show 2 ∣ t from pow_dvd_pow 2 (show 1 ≤ v by omega)) m
  have ho := odd_endpoint_even_exponent hn4 he hN hk hp hs
  have hodd := Nat.odd_iff.mp ho
  have hweak := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hp
  have hk4 : k+4 ≤ N := by
    by_contra! hshort
    have hu : N-k = 2 ∨ N-k = 3 := by omega
    rcases hu with hu|hu
    · have hh := two_terms_eq (by omega : k+2 = N) hs
      exact no_two_even hn4 he hN hweak (by simpa only [add_comm] using hh)
    · apply no_three (by omega : 0 < n) he (k := k)
      rw [sum_Ico_eq_sum_range,hu,show (3:ℕ)=2+1 by decide,sum_range_succ,
        show (2:ℕ)=1+1 by decide,sum_range_succ,sum_range_one,add_zero] at hs
      rwa [show k+3=N by omega]
  have htop : N ≤ (if v=1 then 3 else 2)*m*t := by
    split
    · simpa only [Nat.mul_assoc, ← hn] using hweak
    · have h4 : 4 ∣ n := by
        rw [hn]
        exact dvd_mul_of_dvd_right (show 2^2 ∣ t from pow_dvd_pow 2 (by omega)) m
      have hh := three_term_endpoint_bound (by omega) h4 (by omega : 0 < N)
        (three_terms_fit (by omega : k+3 ≤ N) hs)
      simpa only [Nat.mul_assoc, ← hn] using hh.le
  have hval : padicValNat 2 n = v := by
    rw [hn, padicValNat.mul (by omega : m ≠ 0) (by dsimp [t]; positivity),
      padicValNat.eq_zero_of_not_dvd (by
        intro hd
        have := Nat.mod_eq_zero_of_dvd hd
        have := Nat.odd_iff.mp hmo
        omega)]
    simp [t]
  have hcnt := length_congruence hn4 he (by omega : k ≤ N) hs
  rw [hval,hodd,pow_add] at hcnt
  change N/2-k/2 ≡ 1 [MOD t*4] at hcnt
  have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ N/2-k/2 by omega)).mp hcnt.symm
  obtain ⟨q,hq⟩ := hdiv
  have hq0 : 0 < q := by
    by_contra! hh
    have hz : q=0 := by omega
    rw [hz,mul_zero] at hq
    omega
  have hlen : N-k=8*t*q+2 ∨ N-k=8*t*q+3 := by
    have hh : 2*(t*4*q) = 8*t*q := by ring
    omega
  have htq : (8*q)*t = 8*t*q := by ring
  have hlt : (8*q)*t < ((if v=1 then 3 else 2)*m)*t := by omega
  have hqu : 8*q < (if v=1 then 3 else 2)*m := Nat.lt_of_mul_lt_mul_right hlt
  have hqb : q ≤ ((if v=1 then 3 else 2)*m-1)/8 := by omega
  rcases hlen with h|h
  · exact ⟨q,0,hq0,by decide,hqb,by simpa using h⟩
  · exact ⟨q,1,hq0,by decide,hqb,by simpa using h⟩

private def binaryMod (m x e : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel+1 =>
      let y := binaryMod m x (e/2) fuel
      (y*y*(if e%2=0 then 1 else x))%m

private theorem binaryMod_spec (m x e fuel : ℕ) (he : e < 2^fuel) :
    binaryMod m x e fuel ≡ x^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have h : e=0 := by simpa using he
    subst e
    simp [binaryMod,Nat.ModEq]
  | succ f ih =>
    have hf : e/2 < (2:ℕ)^f := by rw [pow_succ] at he; omega
    have hy := ih (e/2) hf
    rw [binaryMod]
    refine (Nat.mod_modEq _ _).trans ?_
    have hpow : x^e = (x^(e/2))*(x^(e/2))*(if e%2=0 then 1 else x) := calc
      _ = x^(e/2+e/2)*x^(e%2) := by rw [← pow_add]; congr 1; omega
      _ = _ := by
        rw [pow_add]
        rcases Nat.mod_two_eq_zero_or_one e with h|h <;> simp [h]
    rw [hpow]
    exact (hy.mul hy).mul (Nat.ModEq.refl _)

private def fast (p e x : ℕ) : ℕ := binaryMod p x e 9

private theorem fast_spec {p e x : ℕ} (he : e < 512) :
    (fast p e x : ZMod p) = (x : ZMod p)^e := by
  simpa only [fast, Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr (binaryMod_spec p x e 9 he)

private theorem fast_lt {p e x : ℕ} (hp : 0 < p) : fast p e x < p := by
  unfold fast
  rw [show (9:ℕ)=8+1 by rfl,binaryMod]
  exact Nat.mod_lt _ hp

private def fastWindow (p e : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => (fastWindow p e l + fast p e l)%p

private theorem fastWindow_lt {p e l : ℕ} (hp : 0 < p) : fastWindow p e l < p := by
  cases l
  · exact hp
  · exact Nat.mod_lt _ hp

private theorem fastWindow_spec {p e l : ℕ} (he : e < 512) :
    (fastWindow p e l : ZMod p) = window p e 0 l := by
  induction l with
  | zero => simp [fastWindow,window]
  | succ l ih =>
    simp only [fastWindow,ZMod.natCast_mod,Nat.cast_add,ih,fast_spec he,window,
      sum_range_succ,zero_add]

private def avoid (p e l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, x, w =>
      let y := fast p e (x+l)
      if w = y then false
      else avoid p e l t (x+1) ((w+p-fast p e x+y)%p)

private theorem avoid_spec {p e l t x w : ℕ} (hp : 0 < p) (he : e < 512)
    (hw : w < p) (hw' : (w : ZMod p) = window p e x l)
    (h : avoid p e l t x w = true) {j : ℕ} (hj : j < t) :
    window p e (x+j) l ≠ ((x+j+l : ℕ) : ZMod p)^e := by
  induction t generalizing x j w with
  | zero => omega
  | succ t ih =>
      simp only [avoid] at h
      split at h
      · contradiction
      · rename_i hne
        cases j with
        | zero =>
            intro heq
            apply hne
            apply Nat.ModEq.eq_of_lt_of_lt _ hw (fast_lt hp)
            apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
            rw [hw',fast_spec he]
            simpa only [add_zero] using heq
        | succ j =>
            have hs : ((w+p-fast p e x+fast p e (x+l))%p : ℕ) < p := Nat.mod_lt _ hp
            have hh : (((w+p-fast p e x+fast p e (x+l))%p : ℕ) : ZMod p) =
                window p e (x+1) l := by
              have ha : fast p e x ≤ w+p := by have := fast_lt (e:=e) (x:=x) hp; omega
              rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub ha,Nat.cast_add,
                ZMod.natCast_self,add_zero,hw',fast_spec he,fast_spec he,window_step]
            rw [show x+j.succ = x+1+j by omega]
            exact ih hs hh h (show j < t by omega)

private def rejects (p n L : ℕ) : Prop :=
  let e := n%(p-1)
  let l := L%p
  0 < e ∧ e < 512 ∧ avoid p e l p 0 (fastWindow p e l) = true

private instance decRejects (p n L : ℕ) : Decidable (rejects p n L) := by
  unfold rejects
  infer_instance

private theorem rejected {p n k N L R : ℕ} [Fact p.Prime] (hk : k ≤ N)
    (heq : n%(p-1) = R%(p-1)) (hL : (N-k)%p = L%p)
    (htest : rejects p R L) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  have hp : p.Prime := Fact.out
  obtain ⟨he,hfast,havo⟩ := htest
  have hel : R%(p-1) < p-1 := Nat.mod_lt _ (by have := hp.two_le; omega)
  obtain ⟨x,hx,hxx⟩ := endpoint_window he hel heq hk hL hs
  have hh := avoid_spec hp.pos hfast (fastWindow_lt hp.pos) (fastWindow_spec hfast) havo hx
  simp only [zero_add] at hh
  exact hh hxx

private theorem phase_excluded {p T v r d q n m k N : ℕ} [Fact p.Prime]
    (hv : 5 ≤ v) (hn : n = m*2^v) (hk : k ≤ N) (hlen : N-k = 8*2^v*q+d+2)
    (hT : 0 < T) (hr : r = (v-5)%T)
    (hpow : 2^(5+T) ≡ 2^5 [MOD p*(p-1)])
    (htest : rejects p (m*2^(5+r)) (8*2^(5+r)*q+d+2))
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  have hper := phase_congruence _ T v r hT hv hr hpow
  apply rejected (p := p) hk _ _ htest hs
  · rw [hn]
    exact (hper.of_dvd (dvd_mul_left (p-1) p)).mul_left m
  · rw [hlen]
    exact ((((hper.of_dvd (dvd_mul_right p (p-1))).mul_left 8).mul_right q).add_right d).add_right 2
private structure Row where
  p : ℕ
  period : ℕ
  tags : List ℕ

private def tagMask : List ℕ → ℕ
  | [] => 0
  | t::ts => (2^t) ||| tagMask ts

private def Row.bits (r : Row) : ℕ := tagMask r.tags

private theorem tagMask_spec (ts : List ℕ) (i : ℕ) :
    (tagMask ts).testBit i = true ↔ i ∈ ts := by
  induction ts with
  | nil => simp [tagMask]
  | cons t ts ih =>
      simp only [tagMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, ih, List.mem_cons]
      tauto

private def checkTag (m K p i : ℕ) : Prop :=
  let r := i/K
  let z := i%K
  rejects p (m*2^(5+r)) (8*2^(5+r)*(z/2+1)+z%2+2)

private instance decCheckTag (m K p i : ℕ) : Decidable (checkTag m K p i) := by
  unfold checkTag
  infer_instance

private def Valid (m K P : ℕ) (row : Row) : Prop :=
  row.p.Prime ∧ 0 < row.period ∧ row.period ∣ P ∧
  2^(5+row.period) ≡ 2^5 [MOD row.p*(row.p-1)] ∧
  row.tags.all (fun i => decide (checkTag m K row.p i)) = true

private instance decValid (m K P : ℕ) (row : Row) : Decidable (Valid m K P row) := by
  unfold Valid
  infer_instance

private def ValidRows (m K P : ℕ) : List Row → Prop
  | [] => True
  | row::rows => Valid m K P row ∧ ValidRows m K P rows

private theorem get_valid {m K P : ℕ} {row : Row} {rows : List Row}
    (h : ValidRows m K P rows) (hr : row ∈ rows) : Valid m K P row := by
  induction rows with
  | nil => simp at hr
  | cons r rs ih =>
      change Valid m K P r ∧ ValidRows m K P rs at h
      rcases List.mem_cons.mp hr with rfl|hr
      · exact h.1
      · exact ih h.2 hr

private def covered (K : ℕ) (rows : List Row) (a t : ℕ) : Bool :=
  rows.any fun row => row.bits.testBit (K*(a%row.period)+t)

private theorem full_period {m J P v q d n k N : ℕ} {rows : List Row}
    (hP : 0 < P) (hvalid : ValidRows m (2*J) P rows)
    (hcover : ∀ a : Fin P, ∀ t : Fin (2*J), covered (2*J) rows a.val t.val = true)
    (hv : 5 ≤ v) (hn : n = m*2^v) (hk : k ≤ N)
    (hq0 : 0 < q) (hq : q ≤ J) (hd : d < 2) (hlen : N-k = 8*2^v*q+d+2)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  let a := (v-5)%P
  let t := 2*(q-1)+d
  have ht : t < 2*J := by dsimp [t]; omega
  have h := hcover ⟨a,Nat.mod_lt _ hP⟩ ⟨t,ht⟩
  obtain ⟨row,hr,ha⟩ := List.any_eq_true.mp h
  obtain ⟨hp,hT,hTP,hpow,hchecks⟩ := get_valid hvalid hr
  let r := (v-5)%row.period
  have hmod : a%row.period = r := Nat.mod_mod_of_dvd _ hTP
  change row.bits.testBit (2*J*(a%row.period)+t) = true at ha
  rw [hmod,Row.bits,tagMask_spec] at ha
  have htest := of_decide_eq_true (List.all_eq_true.mp hchecks _ ha)
  change rejects row.p (m*2^(5+(2*J*r+t)/(2*J)))
    (8*2^(5+(2*J*r+t)/(2*J))*(((2*J*r+t)%(2*J))/2+1)+((2*J*r+t)%(2*J))%2+2) at htest
  have hdiv : (2*J*r+t)/(2*J) = r := by
    rw [Nat.add_comm (2*J*r), Nat.add_mul_div_left _ _ (by omega : 0 < 2*J),
      Nat.div_eq_of_lt ht, zero_add]
  have hrem : (2*J*r+t)%(2*J) = t := by
    rw [Nat.add_comm (2*J*r), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have htd : t/2+1=q := by dsimp [t]; omega
  have htm : t%2=d := by dsimp [t]; omega
  rw [hdiv,hrem,htd,htm] at htest
  let : Fact row.p.Prime := ⟨hp⟩
  exact phase_excluded hv hn hk hlen hT rfl hpow htest hs

private def smallP (tab : List (List ℕ)) (v t d : ℕ) : ℕ :=
  (tab[v]?.getD [])[2*t+d]?.getD 0

private def smallCheck (m : ℕ) (tab : List (List ℕ)) (v t d : ℕ) : Prop :=
  let p := smallP tab v t d
  p.Prime ∧ rejects p (m*2^(v+1)) (8*2^(v+1)*(t+1)+d+2)

private instance decSmallCheck (m : ℕ) (tab : List (List ℕ)) (v t d : ℕ) :
    Decidable (smallCheck m tab v t d) := by unfold smallCheck; infer_instance

private theorem initial_period {m n k N v q d : ℕ} {tab : List (List ℕ)}
    (hcert : ∀ a : Fin 4, ∀ b : Fin ((3*m-1)/8), ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*m-1)/8 → smallCheck m tab a.val b.val c.val)
    (hv : 0 < v) (hv' : v < 5) (hn : n=m*2^v) (hk : k ≤ N)
    (hq : 0 < q) (hd : d < 2) (hb : q ≤ ((if v=1 then 3 else 2)*m-1)/8)
    (hlen : N-k=8*2^v*q+d+2) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  have ha : v-1 < 4 := by omega
  have hc : (if v-1=0 then 3 else 2) = (if v=1 then 3 else 2) := by
    by_cases h : v=1
    · simp [h]
    · have h' : v-1 ≠ 0 := by omega
      simp [h,h']
  have hb' : q-1 < ((3*m-1)/8) := by
    split at hb <;> omega
  have hb'' : q-1 < ((if v-1=0 then 3 else 2)*m-1)/8 := by rw [hc]; omega
  obtain ⟨hp,hcheck⟩ := hcert ⟨v-1,ha⟩ ⟨q-1,hb'⟩ ⟨d,hd⟩ hb''
  let p := smallP tab (v-1) (q-1) d
  let : Fact p.Prime := ⟨hp⟩
  change rejects p (m*2^(v-1+1)) (8*2^(v-1+1)*(q-1+1)+d+2) at hcheck
  rw [show v-1+1=v by omega, show q-1+1=q by omega, ← hn, ← hlen] at hcheck
  exact rejected (p := p) hk rfl rfl hcheck hs

private def oddScan (n N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, acc =>
      let s := acc+k^n
      if 1 ≤ k ∧ k+2 ≤ N ∧ s=N^n then false else oddScan n N k s

private theorem oddScan_spec {n N t k : ℕ} (ht : t ≤ N) (hk : k < t)
    (hlo : 1 ≤ k) (hhi : k+2 ≤ N)
    (h : oddScan n N t (∑ i ∈ Ico t N, i^n) = true) :
    (∑ i ∈ Ico k N, i^n) ≠ N^n := by
  induction t with
  | zero => omega
  | succ t ih =>
      have hsum : (∑ i ∈ Ico (t+1) N, i^n)+t^n = ∑ i ∈ Ico t N, i^n := by
        simpa only [add_comm] using
          (sum_eq_sum_Ico_succ_bot (by omega : t < N) (fun i : ℕ => i^n)).symm
      simp only [oddScan,hsum] at h
      split at h
      · contradiction
      · rename_i hne
        by_cases he : k=t
        · subst k
          exact fun hb => hne ⟨hlo,hhi,hb⟩
        · exact ih (by omega) (by omega) h

private theorem odd_rejected {m k N : ℕ} (hm : 0 < m) (hN : 3 ≤ N)
    (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hcert : ∀ x : Fin (3*m+1), oddScan m x.val x.val 0 = true)
    (hp : (N-1)^m+(N-2)^m ≤ N^m) (hs : (∑ i ∈ Ico k N, i^m) = N^m) : False := by
  have hu := OMA.R_OeisA230718_conjecture_R1.endpoint_bound hm (by omega) hp
  have h := hcert ⟨N,by omega⟩
  exact oddScan_spec (n := m) (N := N) (t := N) (k := k) le_rfl (by omega) hk0 hk
    (by simpa using h) hs

-- The coverage certificate checks a whole period with bit operations rather
-- than iterating through the Cartesian product of phases and length tags.
private def spread (W b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => b % 2^W ||| (spread W b j <<< W)

private theorem spread_sound {W b j i : ℕ}
    (h : (spread W b j).testBit i = true) : b.testBit (i%W) = true := by
  induction j generalizing i with
  | zero => simp [spread] at h
  | succ j ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft] at h
    simp only [Bool.or_eq_true] at h
    rcases h with hl|hr
    · simp only [Bool.and_eq_true] at hl
      obtain ⟨hi,hb⟩ := hl
      rwa [Nat.mod_eq_of_lt (of_decide_eq_true hi)]
    · simp only [Bool.and_eq_true] at hr
      obtain ⟨hi,hs⟩ := hr
      rw [Nat.mod_eq_sub_mod (of_decide_eq_true hi)]
      exact ih hs

private def wholeMask (K P : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => spread (K*r.period) r.bits (P/r.period) ||| wholeMask K P rs

private def MaskFull (K P : ℕ) (rows : List Row) : Prop :=
  wholeMask K P rows = 2^(K*P)-1

private instance decMaskFull (K P : ℕ) (rows : List Row) : Decidable (MaskFull K P rows) := by
  unfold MaskFull
  infer_instance

private theorem mask_sound {K P i : ℕ} {rows : List Row}
    (h : (wholeMask K P rows).testBit i = true) :
    ∃ r ∈ rows, r.bits.testBit (i%(K*r.period)) = true := by
  induction rows with
  | nil => simp [wholeMask] at h
  | cons r rs ih =>
    rw [wholeMask,Nat.testBit_or] at h
    simp only [Bool.or_eq_true] at h
    rcases h with hr|hs
    · exact ⟨r,List.mem_cons_self,spread_sound hr⟩
    · obtain ⟨r',hr',hb⟩ := ih hs
      exact ⟨r',List.mem_cons_of_mem _ hr',hb⟩

private theorem mask_cover {m K P : ℕ} {rows : List Row}
    (_hK : 0 < K) (_hP : 0 < P) (hv : ValidRows m K P rows) (hc : MaskFull K P rows) :
    ∀ a : Fin P, ∀ t : Fin K, covered K rows a.val t.val = true := by
  intro a t
  let i := K*a.val+t.val
  have hi : i < K*P := by
    have hh := Nat.mul_le_mul_left K (show a.val+1 ≤ P from a.isLt)
    rw [Nat.mul_succ] at hh
    dsimp [i]
    omega
  have hb : (wholeMask K P rows).testBit i = true := by
    rw [show wholeMask K P rows = _ from hc,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  obtain ⟨r,hr,hb'⟩ := mask_sound hb
  obtain ⟨_,hT,_,_,_⟩ := get_valid hv hr
  have hrem : i%(K*r.period) = K*(a.val%r.period)+t.val := by
    have hh := congrArg (fun x : ℕ => K*x+t.val) (Nat.mod_add_div a.val r.period)
    rw [Nat.mul_add,← Nat.mul_assoc] at hh
    dsimp [i]
    rw [← hh,show K*(a.val%r.period)+(K*r.period)*(a.val/r.period)+t.val =
      (K*r.period)*(a.val/r.period)+(K*(a.val%r.period)+t.val) by omega]
    rw [Nat.mul_add_mod]
    apply Nat.mod_eq_of_lt
    have hh' := Nat.mul_le_mul_left K (show a.val%r.period+1 ≤ r.period from Nat.mod_lt _ hT)
    rw [Nat.mul_succ] at hh'
    omega
  exact List.any_eq_true.mpr ⟨r,hr,by rwa [← hrem]⟩

private def rows27 : List Row :=
[  ⟨11, 20, [1, 8, 9, 25, 26, 29, 30, 33, 34, 36, 38, 39, 46, 47, 48, 49, 54, 62, 71, 73, 76, 81, 94, 100, 103, 121, 122, 127, 128, 134, 135, 138, 143, 149, 150, 151, 152, 159, 168, 173, 175, 178, 182, 184, 190, 191, 192, 196, 197, 201, 214, 221, 223, 225, 231, 236]⟩,
   ⟨31, 20, [2, 5, 13, 16, 19, 22, 23, 31, 32, 35, 37, 40, 43, 44, 45, 51, 59, 60, 63, 64, 65, 70, 72, 84, 85, 86, 87, 88, 91, 92, 93, 97, 99, 104, 105, 108, 109, 110, 115, 118, 119, 120, 125, 129, 137, 139, 140, 141, 142, 147, 148, 153, 154, 157, 158, 162, 169, 170, 171, 174, 179, 181, 185, 186, 187, 188, 189, 199, 202, 207, 208, 209, 210, 211, 212, 219, 220, 222, 224, 229, 237, 239]⟩,
   ⟨41, 20, [3, 4, 41, 42, 50, 52, 53, 56, 67, 68, 75, 80, 82, 89, 90, 95, 98, 102, 111, 112, 114, 116, 117, 123, 126, 130, 132, 144, 164, 166, 172, 180, 194, 195, 204, 205, 215, 217, 218, 226, 228, 230, 232, 233, 235]⟩,
   ⟨61, 60, [10, 12, 15, 18, 28, 58, 61, 74, 78, 79, 96, 101, 106, 107, 124, 131, 133, 136, 156, 161, 165, 167, 177, 198, 206, 227, 238, 250, 251, 261, 297, 301, 306, 341, 347, 353, 371, 373, 376, 385, 403, 407, 417, 423, 443, 446, 456, 474, 478, 486, 491, 495, 500, 535, 538, 563, 576, 581, 613, 616, 625, 626, 647, 656, 673, 680, 683, 693, 696, 718]⟩,
   ⟨151, 60, [0, 11, 14, 20, 21, 27, 57, 66, 113, 145, 160, 176, 183, 200, 240, 246, 247, 264, 298, 314, 319, 323, 336, 364, 395, 405, 416, 480, 497, 507, 546, 587, 635, 640, 714]⟩,
   ⟨331, 60, [7, 77, 155, 213, 255, 257, 258, 260, 267, 268, 295, 318, 346, 400, 401, 453, 490, 501, 537, 541, 558, 559, 593, 641, 686, 707]⟩,
   ⟨241, 24, [1, 2, 6, 8, 10, 19, 21, 24, 29, 59, 62, 66, 67, 72, 76, 81, 83, 90, 98, 110, 117, 146, 152, 154, 163, 168, 172, 193, 199, 203, 204, 220, 231, 234, 242, 246, 252, 254, 261, 266, 269]⟩,
   ⟨29, 84, [1, 60, 81, 108, 125, 150, 161, 172, 179, 199, 210, 216, 246, 294, 317, 337, 348, 355, 396, 504, 540, 597, 611, 648, 663, 698, 755, 789, 803, 865, 870, 881, 919, 924, 926, 945, 947]⟩,
   ⟨43, 42, [6, 15, 49, 50, 53, 62, 67, 69, 72, 83, 102, 127, 153, 173, 174, 193, 204, 222, 225, 227, 244, 278, 283, 288, 289, 297, 303, 305, 343, 350, 354, 357, 360, 375, 388, 390, 395, 413, 427, 438, 460, 481, 485]⟩,
   ⟨113, 84, [21, 35, 122, 145, 206, 213, 252, 266, 316, 323, 449, 453, 492, 534, 577, 604, 605, 625, 636, 642, 701, 737, 775, 780, 828, 885, 930, 951, 986]⟩,
   ⟨127, 42, [9, 11, 17, 28, 55, 134, 141, 165, 231, 245, 269, 309, 371, 409, 410, 429, 433, 461, 462, 498, 499, 501]⟩,
   ⟨71, 420, [487, 494, 1377, 1692, 1944, 2103, 2598, 3683, 3793, 4098, 4753, 4818]⟩,
   ⟨211, 420, [467, 643, 936, 972, 1037, 1495, 2838, 3491, 3606, 3617, 4716]⟩,
   ⟨281, 420, [1749, 3996, 4243]⟩,
   ⟨421, 420, [3917, 4877]⟩,
   ⟨181, 180, [554, 1994]⟩,
   ⟨631, 180, [1274]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid27 : ValidRows 27 12 2520 rows27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers27 : MaskFull 12 2520 rows27 := by decide +kernel

private def small27 : List (List ℕ) := [[5, 23, 29, 23, 11, 11, 79, 23, 29, 5, 5, 23, 17, 13, 17, 17, 37, 17, 31, 5], [61, 23, 17, 23, 31, 23, 17, 23, 31, 17, 11, 41], [17, 23, 41, 31, 29, 11, 31, 11, 31, 11, 41, 23], [41, 31, 23, 11, 41, 23, 29, 23, 11, 31, 29, 23]]

private theorem initial27 :
    ∀ a : Fin 4, ∀ b : Fin 10, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*27-1)/8 → smallCheck 27 small27 a.val b.val c.val := by
  decide +kernel

private theorem odd27 :
    ∀ N : Fin 82, oddScan 27 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude27 {n k N v : ℕ} (hn : n = 27*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=27 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd27 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 6 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid27
      (mask_cover (by decide) (by decide) valid27 covers27) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial27 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows29 : List Row :=
[  ⟨7, 6, [7, 10, 15, 16, 17, 18, 29, 36, 45, 48, 49, 52, 59, 60, 70, 71, 77, 78]⟩,
   ⟨13, 12, [0, 3, 4, 8, 9, 19, 21, 26, 30, 31, 34, 38, 39, 41, 43, 44, 46, 47, 50, 56, 65, 66, 67, 68, 69, 74, 76, 82, 86, 87, 92, 93, 98, 104, 106, 108, 114, 115, 116, 123, 124, 125, 126, 131, 138, 146, 148, 149, 150, 151, 152, 153, 156, 159, 164]⟩,
   ⟨19, 18, [12, 22, 25, 26, 33, 40, 57, 62, 72, 75, 84, 96, 98, 111, 112, 134, 135, 137, 138, 140, 141, 142, 145, 146, 157, 158, 165, 166, 168, 173, 179, 189, 190, 203, 205, 210, 218, 219, 225, 241, 243, 247]⟩,
   ⟨73, 18, [6, 21, 27, 28, 34, 35, 37, 42, 46, 51, 53, 54, 56, 61, 63, 64, 76, 81, 83, 86, 88, 89, 90, 106, 107, 110, 116, 118, 119, 122, 128, 147, 148, 156, 159, 167, 169, 170, 180, 181, 182, 193, 194, 195, 196, 200, 201, 206, 221, 224, 240, 242]⟩,
   ⟨37, 36, [2, 5, 11, 23, 24, 55, 79, 85, 95, 103, 127, 192, 226, 229, 231, 249, 252, 256, 257, 307, 310, 349, 361, 369, 373, 376, 378, 416, 424, 439, 463, 466, 475]⟩,
   ⟨109, 36, [1, 14, 160, 174, 222, 223, 230, 232, 263, 271, 275, 290, 296, 326, 337, 347, 360, 415, 454, 464, 481, 496, 501]⟩,
   ⟨11, 20, [9, 17, 20, 29, 30, 34, 35, 45, 55, 73, 74, 80, 83, 88, 96, 110, 111, 129, 132, 134, 139, 141, 146, 147, 165, 186, 195, 197, 200, 202, 221, 229, 246, 256, 259, 269, 278]⟩,
   ⟨31, 20, [13, 15, 18, 27, 40, 41, 51, 54, 65, 71, 78, 79, 85, 90, 97, 105, 107, 114, 125, 127, 136, 163, 166, 173, 185, 188, 190, 191, 198, 203, 219, 223, 226, 233, 237, 244, 247, 248, 251, 258]⟩,
   ⟨41, 20, [5, 49, 53, 58, 61, 135, 142, 144, 152, 153, 161, 183, 192, 208, 209, 217, 241, 242, 254, 273, 277, 279]⟩,
   ⟨61, 60, [32, 130, 181, 253, 265, 349, 356, 493, 502, 727]⟩,
   ⟨151, 60, [167, 457, 646, 651, 730, 799]⟩,
   ⟨181, 180, [109, 1837, 2224, 2264, 2341]⟩,
   ⟨241, 24, [80, 163, 191, 302, 331]⟩,
   ⟨97, 48, [121, 134, 248, 275, 289, 443, 453, 584, 611, 621]⟩,
   ⟨631, 180, [562, 1955]⟩,
   ⟨43, 42, [33, 117, 121, 289, 302, 369, 373, 457, 537, 554]⟩,
   ⟨29, 84, [134, 285, 359, 793]⟩,
   ⟨113, 84, [191, 453, 625, 695, 789, 806, 863, 974, 1031, 1129]⟩,
   ⟨127, 42, [23]⟩,
   ⟨337, 42, [470, 527]⟩,
   ⟨281, 420, [5342]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid29 : ValidRows 29 14 5040 rows29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers29 : MaskFull 14 5040 rows29 := by decide +kernel

private def small29 : List (List ℕ) := [[5, 7, 13, 19, 13, 11, 43, 19, 7, 5, 5, 13, 13, 13, 19, 7, 13, 23, 17, 5], [13, 23, 17, 7, 29, 13, 7, 7, 11, 17, 7, 11, 11, 31], [17, 19, 41, 7, 7, 31, 13, 11, 11, 11, 13, 13, 13, 13], [7, 7, 13, 11, 53, 13, 47, 7, 7, 19, 13, 23, 11, 41]]

private theorem initial29 :
    ∀ a : Fin 4, ∀ b : Fin 10, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*29-1)/8 → smallCheck 29 small29 a.val b.val c.val := by
  decide +kernel

private theorem odd29 :
    ∀ N : Fin 88, oddScan 29 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude29 {n k N v : ℕ} (hn : n = 29*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=29 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd29 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 7 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid29
      (mask_cover (by decide) (by decide) valid29 covers29) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial29 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows31 : List Row :=
[  ⟨7, 6, [3, 6, 7, 10, 17, 18, 28, 29, 35, 36, 49, 52, 57, 58, 59, 60, 71, 78]⟩,
   ⟨13, 12, [0, 4, 8, 11, 15, 20, 21, 26, 31, 34, 38, 39, 41, 42, 43, 44, 46, 47, 50, 56, 65, 66, 69, 74, 75, 76, 77, 82, 86, 93, 97, 98, 99, 104, 105, 106, 108, 114, 116, 121, 123, 124, 125, 126, 127, 131, 146, 148, 149, 151, 152, 156, 158, 159, 161, 164]⟩,
   ⟨19, 18, [0, 5, 22, 25, 32, 45, 62, 67, 68, 70, 72, 83, 86, 93, 100, 106, 110, 128, 129, 132, 134, 137, 140, 147, 148, 150, 156, 163, 165, 172, 176, 177, 180, 182, 187, 191, 198, 213, 214, 218, 231, 235, 250, 251]⟩,
   ⟨73, 18, [14, 16, 19, 27, 30, 38, 44, 53, 64, 69, 76, 79, 80, 81, 88, 96, 108, 111, 118, 135, 138, 145, 146, 151, 152, 154, 157, 160, 166, 169, 170, 173, 181, 184, 192, 193, 200, 201, 212, 222, 223, 224, 229, 230, 232, 234, 236, 238]⟩,
   ⟨37, 36, [9, 33, 37, 51, 73, 84, 92, 95, 103, 107, 115, 167, 195, 216, 219, 221, 240, 248, 249, 275, 278, 300, 302, 303, 306, 337, 361, 366, 391, 416, 431, 446, 451, 458, 496, 499, 501]⟩,
   ⟨109, 36, [2, 13, 23, 190, 205, 256, 263, 264, 286, 298, 307, 318, 325, 341, 349, 350, 355, 373, 420, 454, 473, 489, 493]⟩,
   ⟨11, 20, [1, 7, 35, 36, 53, 55, 57, 61, 66, 80, 84, 89, 109, 110, 119, 129, 160, 165, 169, 173, 175, 185, 195, 197, 223, 229, 236, 248, 251, 256, 272, 279]⟩,
   ⟨31, 20, [23, 27, 28, 32, 33, 40, 74, 76, 79, 83, 85, 88, 91, 97, 115, 117, 124, 136, 153, 178, 180, 196, 200, 203, 204, 221, 253, 257, 260, 265]⟩,
   ⟨41, 20, [3, 5, 12, 41, 54, 68, 104, 132, 140, 141, 145, 148, 152, 166, 167, 171, 186, 191, 208, 209, 222, 227, 234, 277]⟩,
   ⟨61, 60, [73, 122, 130, 135, 139, 192, 201, 216, 231, 415, 481, 527, 577, 589, 619, 673, 704, 838]⟩,
   ⟨151, 60, [24, 111, 247, 468, 544, 558, 695]⟩,
   ⟨181, 180, [63, 1216, 1601]⟩,
   ⟨331, 60, [241, 290, 419, 802, 804, 812]⟩,
   ⟨241, 24, [1, 130, 147, 169, 208, 216, 223, 260, 300]⟩,
   ⟨97, 48, [92, 298, 315, 376, 471, 639]⟩,
   ⟨433, 72, [48, 55, 315, 634]⟩,
   ⟨29, 84, [40, 92, 135, 544, 596, 636, 880, 1100]⟩,
   ⟨71, 420, [1140, 1647, 3327, 4500, 5007, 5416]⟩,
   ⟨113, 84, [300, 376, 639, 804, 1048]⟩,
   ⟨211, 420, [807, 3660, 3736, 5132]⟩,
   ⟨127, 42, [176, 468]⟩,
   ⟨281, 420, [932, 5847]⟩,
   ⟨421, 420, [2612]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid31 : ValidRows 31 14 5040 rows31 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers31 : MaskFull 14 5040 rows31 := by decide +kernel

private def small31 : List (List ℕ) := [[5, 7, 13, 13, 11, 11, 23, 7, 7, 5, 5, 13, 11, 13, 7, 7, 11, 11, 19, 5, 5, 7], [13, 13, 17, 19, 19, 13, 17, 7, 19, 17, 7, 29, 11, 11], [17, 7, 7, 7, 7, 31, 13, 19, 13, 13, 31, 13, 13, 23], [41, 7, 13, 11, 13, 13, 11, 13, 7, 29, 13, 37, 19, 11]]

private theorem initial31 :
    ∀ a : Fin 4, ∀ b : Fin 11, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*31-1)/8 → smallCheck 31 small31 a.val b.val c.val := by
  decide +kernel

private theorem odd31 :
    ∀ N : Fin 94, oddScan 31 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude31 {n k N v : ℕ} (hn : n = 31*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=31 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd31 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 7 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid31
      (mask_cover (by decide) (by decide) valid31 covers31) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial31 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows33 : List Row :=
[  ⟨19, 18, [0, 4, 5, 9, 14, 22, 24, 25, 26, 27, 29, 34, 36, 37, 40, 43, 47, 48, 53, 55, 58, 59, 67, 68, 69, 74, 76, 79, 81, 84, 87, 88, 99, 108, 113, 121, 122, 124, 125, 126, 132, 134, 146, 153, 155, 156, 157, 158, 160, 165, 166, 173, 174, 175, 178, 182, 183, 187, 188, 189, 192, 194, 195, 197, 200, 204, 206, 207, 208, 209, 214, 215, 223, 226, 227, 231, 232, 234, 238, 239, 240, 241, 243, 244, 246, 247, 248, 249, 252, 254, 257, 258, 259, 262, 266, 272, 273, 274, 276, 280, 281, 282, 283, 285]⟩,
   ⟨11, 20, [1, 2, 7, 8, 14, 18, 19, 22, 27, 30, 31, 37, 38, 39, 40, 51, 62, 64, 69, 71, 74, 76, 82, 84, 90, 91, 92, 93, 96, 100, 101, 105, 122, 125, 133, 135, 137, 142, 147, 152, 156, 158, 159, 161, 168, 169, 191, 193, 194, 197, 198, 201, 202, 208, 210, 211, 218, 219, 221, 222, 224, 225, 230, 242, 251, 257, 260, 265, 268, 282, 284, 285, 287, 292, 295, 316]⟩,
   ⟨31, 20, [0, 5, 9, 12, 13, 21, 23, 24, 25, 26, 28, 35, 36, 41, 42, 47, 49, 50, 54, 60, 63, 65, 66, 67, 70, 75, 81, 85, 86, 87, 88, 89, 94, 95, 103, 106, 111, 115, 116, 117, 118, 119, 120, 126, 131, 132, 134, 136, 145, 153, 155, 162, 165, 172, 173, 175, 177, 180, 183, 186, 187, 190, 199, 200, 203, 204, 205, 206, 207, 209, 212, 215, 216, 217, 220, 227, 235, 240, 243, 244, 245, 250, 252, 253, 255, 256, 271, 272, 273, 274, 275, 276, 279, 280, 281, 289, 291, 296, 297, 300, 301, 302, 304, 305, 306, 311, 314, 315]⟩,
   ⟨41, 20, [17, 43, 44, 45, 46, 52, 53, 56, 57, 58, 59, 61, 68, 73, 77, 79, 80, 107, 108, 110, 113, 124, 127, 130, 139, 140, 143, 144, 146, 150, 154, 160, 164, 166, 176, 178, 185, 188, 192, 195, 196, 214, 229, 233, 236, 237, 238, 239, 246, 247, 261, 263, 266, 267, 269, 270, 277, 278, 283, 286, 293, 299, 303, 308, 309, 313, 317]⟩,
   ⟨73, 18, [1, 2, 13, 16, 46, 54, 56, 63, 66, 71, 72, 80, 83, 85, 91, 93, 94, 95, 97, 102, 103, 106, 107, 110, 111, 114, 115, 116, 117, 118, 119, 120, 123, 128, 129, 130, 131, 136, 138, 144, 145, 148, 171, 181, 184, 190, 198, 202, 203, 210, 212, 213, 216, 217, 219, 224, 235, 237, 245, 251, 255, 260, 263, 264, 267, 270, 275, 277, 278]⟩,
   ⟨37, 36, [3, 6, 8, 10, 11, 21, 31, 32, 39, 45, 51, 61, 65, 75, 139, 141, 149, 168, 185, 191, 196, 205, 211, 225, 230, 242, 256, 271, 279, 287, 291, 294, 295, 298, 299, 305, 307, 311, 320, 321, 323, 353, 358, 365, 370, 384, 397, 429, 479, 484, 487, 499, 509, 510, 513, 518, 544, 567, 574]⟩,
   ⟨109, 36, [19, 20, 23, 50, 57, 64, 98, 228, 253, 269, 296, 326, 330, 333, 340, 349, 352, 363, 374, 386, 388, 392, 400, 427, 437, 439, 440, 447, 468, 541, 575]⟩,
   ⟨61, 60, [72, 78, 151, 170, 234, 254, 258, 259, 264, 288, 324, 419, 461, 543, 561, 569, 618, 627, 644, 656, 672, 737, 739, 749, 761, 797, 803, 807, 810, 814, 930, 947]⟩,
   ⟨151, 60, [15, 109, 114, 167, 179, 223, 241, 368, 422, 449, 501, 548, 554, 614, 688, 723, 868, 872]⟩,
   ⟨181, 180, [104, 458, 638, 646, 738, 894, 1043, 1222, 1590, 1603, 1898]⟩,
   ⟨331, 60, [33, 163, 231, 318, 319, 335, 353, 354, 769, 819, 822]⟩,
   ⟨241, 24, [29, 74, 112, 174, 221, 225, 266, 289, 334, 359, 366, 368]⟩,
   ⟨433, 72, [142, 162, 167, 738]⟩,
   ⟨29, 84, [33, 225, 289, 304, 609, 801, 1136, 1249]⟩,
   ⟨43, 42, [193, 481, 496]⟩,
   ⟨71, 420, [97, 112, 673, 1057, 1072, 1712, 2337, 3632, 4912, 5217, 5473, 6433]⟩,
   ⟨127, 42, [1, 80, 176]⟩,
   ⟨631, 180, [112]⟩,
   ⟨421, 420, [2672, 4592]⟩,
   ⟨1321, 60, [417]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid33 : ValidRows 33 16 2520 rows33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers33 : MaskFull 16 2520 rows33 := by decide +kernel

private def small33 : List (List ℕ) := [[5, 11, 19, 19, 11, 29, 43, 19, 17, 5, 5, 17, 11, 13, 17, 17, 37, 11, 11, 5, 5, 71, 17, 11], [19, 19, 17, 19, 19, 43, 17, 19, 17, 17, 11, 43, 11, 11, 19, 11], [17, 19, 19, 19, 11, 29, 19, 11, 31, 29, 19, 41, 31, 29, 29, 29], [19, 19, 19, 29, 19, 41, 53, 29, 19, 19, 19, 19, 11, 19, 37, 29]]

private theorem initial33 :
    ∀ a : Fin 4, ∀ b : Fin 12, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*33-1)/8 → smallCheck 33 small33 a.val b.val c.val := by
  decide +kernel

private theorem odd33 :
    ∀ N : Fin 100, oddScan 33 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude33 {n k N v : ℕ} (hn : n = 33*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=33 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd33 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 8 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid33
      (mask_cover (by decide) (by decide) valid33 covers33) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial33 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows35 : List Row :=
[  ⟨7, 6, [7, 10, 17, 18, 19, 20, 31, 33, 40, 47, 51, 54, 55, 58, 67, 68, 80, 81, 87, 88, 94, 95]⟩,
   ⟨13, 12, [0, 3, 4, 8, 9, 14, 15, 21, 23, 28, 30, 34, 35, 38, 42, 43, 45, 49, 50, 52, 53, 56, 64, 73, 74, 75, 76, 77, 78, 79, 84, 86, 92, 98, 99, 104, 105, 110, 111, 112, 118, 120, 122, 130, 131, 132, 139, 140, 141, 144, 149, 156, 158, 166, 168, 169, 170, 171, 172, 173, 175, 178, 181, 186]⟩,
   ⟨19, 18, [4, 12, 26, 28, 29, 39, 60, 62, 64, 66, 70, 84, 86, 92, 96, 102, 109, 112, 121, 124, 125, 134, 135, 142, 144, 146, 153, 156, 157, 159, 165, 166, 186, 188, 193, 194, 203, 208, 214, 216, 231, 234, 240, 241, 244, 255, 261, 274, 281, 283]⟩,
   ⟨73, 18, [1, 2, 6, 11, 16, 21, 22, 32, 36, 37, 38, 48, 49, 65, 78, 85, 89, 90, 97, 100, 101, 108, 117, 120, 126, 137, 155, 158, 161, 162, 167, 168, 174, 179, 181, 182, 187, 189, 192, 198, 204, 213, 218, 219, 220, 229, 230, 233, 242, 248, 249, 251, 252, 253, 254, 256, 258, 264]⟩,
   ⟨37, 36, [13, 24, 27, 71, 82, 107, 119, 128, 145, 148, 221, 228, 238, 262, 285, 288, 329, 334, 345, 349, 371, 406, 420, 473, 503, 505, 509, 558, 564, 572]⟩,
   ⟨109, 36, [25, 44, 61, 93, 133, 205, 282, 293, 318, 330, 340, 357, 359, 379, 381, 386, 395, 416, 466, 484, 485, 510, 545, 551, 566]⟩,
   ⟨31, 20, [5, 10, 18, 25, 26, 27, 32, 37, 41, 44, 52, 57, 63, 64, 71, 72, 78, 83, 85, 90, 95, 109, 110, 115, 116, 121, 123, 129, 133, 152, 155, 165, 172, 173, 180, 183, 185, 187, 189, 192, 197, 202, 210, 213, 217, 223, 224, 238, 243, 253, 255, 257, 263, 266, 270, 275, 277, 281, 282, 283, 293, 297, 300, 311, 315]⟩,
   ⟨61, 60, [46, 65, 128, 138, 146, 160, 218, 219, 229, 236, 264, 301, 320, 389, 409, 425, 428, 447, 455, 456, 467, 526, 539, 564, 569, 581, 608, 622, 633, 639, 641, 647, 659, 661, 685, 695, 699, 714, 722, 736, 793, 794, 800, 859, 887, 889, 891, 896, 920, 927, 947, 948, 953, 957]⟩,
   ⟨151, 60, [142, 179, 233, 261, 313, 421, 648, 765, 839, 840]⟩,
   ⟨181, 180, [69, 351, 851, 877, 914, 1429, 1496, 1791, 2254, 2456, 2648, 2651]⟩,
   ⟨331, 60, [59, 249, 381, 416, 728]⟩,
   ⟨241, 24, [27, 41, 91, 109, 152, 233, 251, 283, 344, 351, 352, 371]⟩,
   ⟨97, 48, [59, 119, 159, 179, 219, 301, 449, 467, 503, 543, 544, 563, 603]⟩,
   ⟨433, 72, [46, 59, 83, 160, 311, 622, 659, 1069]⟩,
   ⟨127, 42, [161, 257, 353, 449, 545]⟩,
   ⟨211, 420, [2753, 4673]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid35 : ValidRows 35 16 5040 rows35 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers35 : MaskFull 16 5040 rows35 := by decide +kernel

private def small35 : List (List ℕ) := [[5, 7, 13, 23, 13, 23, 41, 19, 7, 5, 5, 13, 13, 13, 17, 7, 13, 17, 19, 5, 5, 13, 7, 31, 23, 13], [13, 19, 17, 7, 19, 13, 7, 7, 37, 17, 7, 31, 13, 43, 13, 17], [17, 23, 31, 7, 7, 19, 13, 23, 13, 13, 13, 13, 13, 13, 37, 13], [7, 7, 13, 53, 37, 13, 43, 7, 7, 19, 13, 19, 37, 43, 7, 7]]

private theorem initial35 :
    ∀ a : Fin 4, ∀ b : Fin 13, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*35-1)/8 → smallCheck 35 small35 a.val b.val c.val := by
  decide +kernel

private theorem odd35 :
    ∀ N : Fin 106, oddScan 35 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude35 {n k N v : ℕ} (hn : n = 35*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=35 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd35 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 8 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid35
      (mask_cover (by decide) (by decide) valid35 covers35) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial35 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows37 : List Row :=
[  ⟨7, 6, [3, 6, 7, 10, 17, 21, 22, 35, 36, 37, 43, 44, 50, 51, 61, 64, 73, 74, 75, 76, 87, 88, 89, 91, 98, 105]⟩,
   ⟨13, 12, [0, 4, 8, 11, 15, 16, 19, 24, 25, 30, 32, 34, 39, 42, 46, 47, 49, 54, 55, 56, 58, 59, 62, 72, 81, 82, 85, 86, 94, 95, 96, 97, 102, 107, 110, 117, 121, 122, 126, 127, 132, 133, 134, 136, 142, 146, 148, 153, 155, 156, 157, 160, 162, 163, 167, 176, 186, 188, 189, 191, 192, 200, 202, 203, 205, 208, 214, 215]⟩,
   ⟨19, 18, [1, 12, 16, 28, 31, 32, 41, 52, 53, 60, 68, 71, 82, 85, 86, 92, 96, 102, 106, 108, 121, 122, 134, 135, 150, 175, 177, 178, 185, 186, 193, 194, 198, 200, 204, 208, 217, 221, 224, 227, 229, 230, 231, 239, 243, 245, 255, 262, 269, 273, 276, 278, 281, 286, 294, 298, 301, 316, 319, 322]⟩,
   ⟨73, 18, [0, 9, 11, 13, 14, 15, 20, 26, 29, 30, 33, 39, 42, 46, 56, 57, 63, 66, 69, 77, 83, 84, 93, 99, 103, 110, 113, 116, 117, 119, 120, 124, 126, 128, 136, 138, 141, 153, 160, 164, 165, 166, 168, 173, 176, 179, 180, 201, 216, 228, 232, 234, 244, 246, 248, 257, 258, 261, 274, 279, 282, 285, 293, 296, 302, 312, 315, 320]⟩,
   ⟨37, 36, [18, 23, 40, 65, 67, 80, 104, 123, 131, 139, 161, 171, 174, 209, 210, 211, 256, 284, 295, 300, 306, 309, 317, 329, 332, 351, 391, 394, 414, 425, 473, 480, 511, 512, 515, 516, 544, 571, 607, 611, 641]⟩,
   ⟨109, 36, [38, 109, 137, 149, 190, 218, 254, 386, 389, 428, 461, 472, 573, 612, 619, 642]⟩,
   ⟨11, 20, [1, 9, 33, 38, 45, 54, 56, 57, 67, 68, 73, 78, 92, 101, 112, 117, 120, 125, 138, 139, 142, 151, 182, 187, 197, 200, 201, 212, 221, 222, 223, 248, 252, 259, 264, 269, 272, 282, 283, 293, 297, 316, 319, 331, 333, 340, 345, 354, 356]⟩,
   ⟨31, 20, [20, 22, 23, 26, 27, 28, 29, 31, 32, 34, 43, 48, 52, 53, 59, 63, 70, 71, 94, 99, 100, 103, 105, 106, 124, 128, 140, 143, 147, 153, 162, 170, 171, 172, 176, 178, 180, 184, 189, 192, 196, 203, 207, 210, 211, 214, 225, 226, 236, 242, 247, 249, 250, 254, 268, 270, 273, 279, 284, 286, 287, 306, 310, 311, 314, 326, 328, 344]⟩,
   ⟨41, 20, [3, 5, 74, 75, 77, 90, 98, 108, 131, 135, 146, 150, 164, 166, 173, 198, 219, 244, 256, 290, 291, 317, 320, 322, 341, 342, 347, 355, 359]⟩,
   ⟨61, 60, [66, 79, 218, 308, 315, 370, 441, 455, 470, 649, 696, 731, 887, 1018]⟩,
   ⟨151, 60, [104, 217, 261, 515, 668, 675, 711, 718, 726, 738, 835, 849, 865, 947, 954, 965, 1028, 1071]⟩,
   ⟨181, 180, [154, 299, 396, 535, 897, 1323, 1374, 1926, 1949, 2399, 2841, 2920]⟩,
   ⟨331, 60, [83, 295, 727, 895, 963, 1044]⟩,
   ⟨97, 48, [2, 112, 154, 166, 218, 328, 347, 370, 382, 434, 544, 563, 586, 598, 650, 760, 779]⟩,
   ⟨241, 24, [71, 131, 287]⟩,
   ⟨631, 180, [802, 1678]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid37 : ValidRows 37 18 720 rows37 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers37 : MaskFull 18 720 rows37 := by decide +kernel

private def small37 : List (List ℕ) := [[5, 7, 13, 13, 11, 11, 37, 7, 7, 5, 5, 13, 13, 13, 7, 7, 13, 19, 17, 5, 5, 7, 7, 41, 23, 13], [13, 13, 17, 19, 23, 13, 17, 7, 17, 17, 7, 19, 17, 11, 13, 17, 19, 31], [17, 7, 7, 7, 7, 11, 13, 11, 13, 11, 19, 13, 13, 19, 11, 7, 7, 7], [41, 7, 13, 11, 13, 13, 23, 13, 7, 29, 13, 23, 11, 19, 11, 7, 13, 13]]

private theorem initial37 :
    ∀ a : Fin 4, ∀ b : Fin 13, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*37-1)/8 → smallCheck 37 small37 a.val b.val c.val := by
  decide +kernel

private theorem odd37 :
    ∀ N : Fin 112, oddScan 37 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude37 {n k N v : ℕ} (hn : n = 37*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=37 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd37 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 9 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid37
      (mask_cover (by decide) (by decide) valid37 covers37) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial37 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows39 : List Row :=
[  ⟨19, 18, [0, 4, 5, 9, 14, 24, 26, 27, 28, 29, 31, 38, 40, 41, 44, 47, 51, 52, 54, 59, 61, 64, 65, 75, 76, 77, 82, 84, 87, 88, 91, 94, 97, 98, 106, 107, 111, 120, 127, 135, 136, 138, 139, 140, 142, 143, 148, 150, 161, 164, 171, 173, 174, 175, 176, 178, 179, 180, 185, 186, 193, 194, 195, 196, 200, 204, 205, 209, 210, 211, 216, 218, 219, 221, 224, 228, 230, 231, 234, 235, 240, 241, 249, 250, 254, 255, 259, 260, 262, 266, 267, 270, 271, 273, 274, 276, 277, 278, 279, 282, 284, 287, 289, 290, 291, 294, 298, 306, 307, 308, 310, 314, 315, 316, 317, 319, 323]⟩,
   ⟨11, 20, [9, 16, 18, 21, 24, 29, 32, 36, 37, 38, 41, 42, 43, 44, 56, 57, 67, 68, 73, 78, 93, 94, 100, 103, 106, 108, 112, 113, 117, 120, 124, 125, 136, 138, 139, 141, 148, 161, 165, 168, 170, 175, 177, 181, 186, 187, 188, 189, 194, 196, 209, 212, 213, 223, 224, 234, 236, 238, 245, 247, 249, 252, 253, 256, 257, 258, 262, 269, 272, 280, 281, 288, 293, 314, 317, 318, 321, 322, 328, 331, 332, 333, 340, 341, 345, 354]⟩,
   ⟨31, 20, [0, 3, 4, 5, 10, 12, 13, 15, 33, 39, 40, 45, 46, 51, 52, 53, 55, 58, 61, 62, 63, 66, 72, 74, 79, 82, 83, 88, 90, 91, 92, 95, 98, 99, 102, 110, 111, 114, 115, 116, 118, 123, 129, 130, 133, 134, 135, 142, 143, 145, 146, 147, 150, 156, 159, 163, 164, 173, 178, 179, 185, 191, 192, 193, 195, 197, 198, 205, 208, 219, 220, 221, 222, 229, 230, 237, 239, 240, 241, 242, 248, 255, 261, 263, 266, 267, 268, 271, 275, 278, 279, 282, 283, 285, 286, 287, 289, 292, 295, 298, 299, 302, 303, 313, 315, 316, 319, 320, 323, 324, 325, 327, 336, 337, 343, 348, 353, 358, 359]⟩,
   ⟨41, 20, [30, 35, 47, 49, 50, 59, 60, 64, 65, 76, 77, 80, 81, 87, 97, 119, 121, 122, 131, 132, 140, 151, 154, 158, 162, 167, 169, 171, 174, 176, 180, 182, 184, 200, 216, 233, 235, 244, 246, 254, 264, 265, 276, 277, 290, 291, 300, 301, 304, 305, 309, 310, 311, 312, 326, 329, 330, 334, 335, 339, 347, 349, 352, 355]⟩,
   ⟨73, 18, [1, 2, 12, 13, 16, 18, 30, 35, 50, 60, 62, 66, 69, 71, 74, 79, 80, 81, 83, 90, 93, 101, 103, 104, 105, 109, 113, 114, 115, 118, 119, 122, 123, 124, 128, 129, 130, 131, 132, 133, 134, 137, 144, 145, 146, 147, 149, 152, 154, 156, 162, 163, 166, 191, 192, 197, 203, 206, 212, 214, 215, 222, 226, 227, 233, 236, 238, 239, 242, 243, 246, 252, 257, 263, 265, 275, 280, 281, 285, 286, 293, 295, 296, 299, 300, 302, 304, 309, 311, 312, 318]⟩,
   ⟨37, 36, [3, 6, 8, 11, 19, 20, 22, 23, 33, 34, 43, 48, 57, 67, 73, 89, 95, 155, 157, 160, 167, 188, 207, 213, 223, 225, 229, 245, 247, 248, 253, 272, 288, 303, 305, 313, 320, 321, 322, 327, 331, 334, 343, 344, 345, 346, 347, 357, 358, 361, 363, 372, 379, 387, 392, 416, 432, 445, 449, 532, 537, 547, 561, 569, 571, 572, 577, 582, 585, 592, 596, 644]⟩,
   ⟨109, 36, [7, 10, 15, 17, 46, 55, 56, 58, 63, 78, 85, 96, 116, 244, 251, 283, 332, 356, 360, 370, 380, 394, 397, 410, 420, 434, 441, 491, 494, 507, 513, 514, 526, 531, 541, 588, 593, 645]⟩,
   ⟨61, 60, [1, 70, 126, 153, 157, 166, 172, 183, 190, 202, 207, 232, 284, 296, 297, 306, 307, 513, 517, 575, 585, 591, 619, 666, 698, 716, 721, 727, 789, 805, 847, 872, 903, 921, 924, 934, 963, 1017, 1062, 1071]⟩,
   ⟨151, 60, [8, 48, 85, 201, 203, 214, 217, 259, 308, 366, 367, 374, 391, 414, 465, 630, 633, 634, 734, 739, 740, 774, 816, 829, 846, 990]⟩,
   ⟨181, 180, [25, 377, 512, 748, 880, 945, 1014, 1802, 2146, 2370, 2590, 2664]⟩,
   ⟨331, 60, [69, 357, 385, 388, 728, 791, 806, 809]⟩,
   ⟨241, 24, [8, 37, 86, 99, 100, 126, 177, 224, 248, 253, 273, 285, 289, 290, 315, 316, 382, 386]⟩,
   ⟨433, 72, [170, 199, 774, 847, 1030]⟩,
   ⟨43, 42, [32, 73, 74, 165, 177, 248, 273, 289, 290, 302, 381, 393, 501, 518, 609, 705, 721]⟩,
   ⟨29, 84, [57, 489, 505, 506, 717, 722, 734, 937, 938, 1041, 1112, 1328, 1369, 1370, 1473]⟩,
   ⟨127, 42, [69, 86, 140, 194, 397, 464, 597]⟩,
   ⟨281, 420, [1797, 4178]⟩,
   ⟨421, 420, [1166, 3704]⟩,
   ⟨211, 420, [4406]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid39 : ValidRows 39 18 2520 rows39 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers39 : MaskFull 18 2520 rows39 := by decide +kernel

private def small39 : List (List ℕ) := [[5, 23, 19, 19, 13, 11, 59, 19, 19, 5, 5, 29, 29, 13, 19, 19, 23, 23, 19, 5, 5, 43, 11, 37, 17, 17, 19, 11], [19, 19, 17, 19, 19, 47, 17, 19, 11, 17, 23, 11, 11, 31, 19, 11, 11, 19], [17, 19, 19, 19, 11, 29, 19, 11, 11, 11, 19, 23, 23, 31, 29, 23, 11, 11], [19, 19, 19, 11, 19, 23, 31, 23, 19, 19, 19, 19, 11, 19, 37, 29, 29, 19]]

private theorem initial39 :
    ∀ a : Fin 4, ∀ b : Fin 14, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*39-1)/8 → smallCheck 39 small39 a.val b.val c.val := by
  decide +kernel

private theorem odd39 :
    ∀ N : Fin 118, oddScan 39 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude39 {n k N v : ℕ} (hn : n = 39*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=39 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd39 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 9 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid39
      (mask_cover (by decide) (by decide) valid39 covers39) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial39 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows41 : List Row :=
[  ⟨7, 6, [7, 10, 21, 22, 23, 24, 35, 36, 37, 38, 41, 48, 55, 63, 66, 67, 70, 77, 83, 84, 97, 98, 100, 101, 107, 108, 114, 115]⟩,
   ⟨13, 12, [0, 3, 4, 8, 9, 14, 15, 25, 27, 32, 34, 42, 43, 46, 50, 51, 53, 58, 61, 62, 64, 65, 68, 79, 80, 89, 90, 91, 92, 93, 94, 95, 96, 104, 106, 112, 117, 119, 122, 123, 128, 129, 134, 135, 138, 140, 146, 148, 150, 159, 162, 163, 164, 171, 172, 173, 176, 180, 185, 192, 194, 198, 199, 206, 208, 209, 210, 211, 212, 213, 215, 222, 225, 230, 236, 237, 238]⟩,
   ⟨19, 18, [4, 12, 17, 28, 30, 31, 33, 39, 44, 46, 54, 76, 82, 86, 104, 106, 112, 116, 119, 120, 122, 132, 139, 146, 154, 170, 179, 182, 188, 193, 196, 207, 208, 214, 222, 226, 230, 231, 239, 240, 242, 244, 251, 258, 265, 266, 267, 270, 279, 285, 296, 301, 304, 309, 314, 321, 322, 325, 336, 339, 342, 344, 350, 351, 353, 356, 359]⟩,
   ⟨73, 18, [2, 6, 11, 18, 19, 25, 26, 27, 29, 32, 40, 45, 47, 52, 56, 57, 61, 62, 64, 72, 73, 80, 81, 87, 99, 105, 111, 121, 133, 136, 140, 145, 148, 150, 152, 159, 160, 164, 167, 174, 177, 195, 198, 200, 201, 202, 205, 206, 216, 219, 241, 268, 269, 271, 272, 273, 274, 284, 286, 289, 290, 294, 298, 302, 312, 316, 318, 327, 328, 334, 346]⟩,
   ⟨37, 36, [5, 16, 59, 74, 85, 88, 109, 118, 126, 131, 147, 169, 245, 252, 253, 257, 326, 343, 358, 361, 365, 373, 409, 418, 419, 435, 473, 485, 491, 498, 583, 585, 593, 596, 598, 613, 619, 659, 671]⟩,
   ⟨109, 36, [20, 69, 124, 153, 165, 233, 256, 260, 280, 287, 297, 311, 313, 345, 360, 486, 511, 549, 552, 605, 612, 617, 668, 673, 675, 680, 703, 709]⟩,
   ⟨11, 20, [1, 6, 7, 31, 60, 64, 71, 75, 80, 81, 86, 90, 97, 102, 110, 111, 125, 151, 152, 155, 167, 177, 178, 183, 209, 216, 220, 223, 231, 234, 240, 241, 246, 247, 262, 263, 273, 286, 303, 304, 320, 337, 350, 353, 377, 383, 395, 398]⟩,
   ⟨31, 20, [0, 10, 17, 18, 19, 29, 45, 46, 57, 63, 69, 78, 87, 99, 109, 113, 129, 132, 134, 136, 137, 149, 154, 158, 160, 166, 170, 181, 206, 219, 224, 235, 238, 253, 257, 258, 259, 264, 268, 269, 289, 294, 296, 299, 300, 309, 312, 321, 326, 333, 348, 349, 376, 379, 380, 391]⟩,
   ⟨41, 20, [21, 49, 54, 56, 59, 72, 74, 93, 98, 101, 108, 144, 182, 188, 190, 205, 212, 229, 232, 261, 271, 292, 297, 311, 315, 330, 338, 341, 351, 365, 366, 384]⟩,
   ⟨61, 60, [33, 103, 189, 285, 314, 318, 424, 540, 589, 794, 830, 973, 993, 1070, 1144]⟩,
   ⟨151, 60, [52, 184, 191, 685, 823, 943, 989, 1114, 1174, 1189]⟩,
   ⟨181, 180, [428, 769, 833, 979, 1542, 2285, 2614, 3527]⟩,
   ⟨331, 60, [394, 539, 617, 769, 904, 961]⟩,
   ⟨241, 24, [19, 52, 102, 113, 126, 170, 232, 253, 292]⟩,
   ⟨97, 48, [13, 259, 342, 389, 410, 472, 493, 583, 629, 822, 833, 846, 869]⟩,
   ⟨433, 72, [103, 823, 833, 1326, 1432]⟩,
   ⟨631, 180, [1850, 2392, 3139]⟩,
   ⟨29, 84, [389, 629, 869, 1109]⟩,
   ⟨211, 420, [1589, 5189, 6389]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid41 : ValidRows 41 20 5040 rows41 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers41 : MaskFull 20 5040 rows41 := by decide +kernel

private def small41 : List (List ℕ) := [[5, 7, 13, 23, 11, 11, 31, 23, 7, 5, 5, 13, 11, 13, 17, 7, 11, 11, 43, 5, 5, 11, 7, 19, 17, 13, 11, 11, 13, 5], [13, 19, 17, 7, 19, 13, 7, 7, 17, 17, 7, 37, 11, 11, 13, 11, 41, 7, 13, 13], [17, 19, 19, 7, 7, 19, 13, 29, 13, 13, 13, 13, 13, 13, 23, 13, 19, 7, 7, 19], [7, 7, 13, 11, 19, 13, 11, 7, 7, 53, 13, 19, 53, 11, 7, 7, 13, 13, 11, 19]]

private theorem initial41 :
    ∀ a : Fin 4, ∀ b : Fin 15, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*41-1)/8 → smallCheck 41 small41 a.val b.val c.val := by
  decide +kernel

private theorem odd41 :
    ∀ N : Fin 124, oddScan 41 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude41 {n k N v : ℕ} (hn : n = 41*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=41 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd41 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 10 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid41
      (mask_cover (by decide) (by decide) valid41 covers41) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial41 (by omega) (by omega) hn (by omega) hq hd hb hl hs

private def rows43 : List Row :=
[  ⟨7, 6, [3, 6, 7, 10, 17, 23, 24, 37, 38, 40, 41, 47, 48, 54, 55, 67, 70, 81, 82, 83, 84, 95, 96, 97, 98, 101, 108, 115]⟩,
   ⟨13, 12, [0, 4, 8, 11, 15, 16, 21, 26, 27, 32, 34, 36, 43, 46, 50, 51, 53, 58, 60, 61, 62, 64, 65, 68, 79, 80, 89, 90, 93, 94, 104, 105, 106, 107, 112, 117, 118, 119, 122, 129, 133, 134, 138, 140, 141, 146, 147, 148, 150, 156, 162, 164, 169, 171, 172, 173, 176, 180, 181, 185, 194, 198, 199, 206, 208, 209, 211, 212, 222, 224, 225, 227, 230, 236, 237, 238, 239]⟩,
   ⟨19, 18, [0, 4, 5, 9, 32, 35, 44, 45, 49, 52, 56, 62, 66, 73, 74, 77, 90, 92, 93, 94, 100, 102, 113, 114, 116, 122, 129, 132, 139, 140, 149, 152, 154, 155, 162, 166, 179, 184, 189, 191, 192, 194, 200, 223, 226, 232, 240, 242, 244, 245, 249, 252, 254, 258, 260, 265, 268, 275, 282, 283, 284, 289, 290, 311, 316, 317, 326, 333, 339, 340, 349, 350, 352]⟩,
   ⟨73, 18, [2, 11, 14, 20, 22, 25, 28, 29, 30, 31, 33, 34, 42, 43, 57, 63, 72, 76, 80, 91, 99, 103, 109, 110, 111, 125, 131, 136, 138, 159, 164, 169, 176, 183, 186, 195, 198, 207, 208, 211, 212, 213, 214, 220, 222, 229, 233, 234, 236, 251, 271, 273, 274, 279, 285, 286, 298, 299, 302, 304, 306, 308, 312, 318, 320, 328, 332, 343, 346, 353, 354]⟩,
   ⟨37, 36, [18, 69, 75, 86, 128, 135, 142, 145, 153, 163, 170, 196, 270, 314, 342, 361, 368, 372, 399, 419, 428, 429, 447, 493, 494, 505, 508, 510, 557, 579, 601, 608, 615, 619, 629, 669, 673, 685, 690]⟩,
   ⟨109, 36, [1, 12, 19, 88, 151, 177, 197, 269, 296, 297, 309, 325, 351, 410, 431, 435, 466, 472, 502, 565, 566, 590, 591, 632, 657, 663, 675, 694]⟩,
   ⟨11, 20, [1, 7, 22, 31, 45, 47, 63, 85, 87, 102, 104, 111, 113, 119, 120, 124, 125, 153, 165, 167, 178, 188, 199, 201, 216, 235, 238, 241, 245, 246, 262, 271, 273, 280, 281, 297, 302, 311, 321, 338, 353, 356, 359, 364, 367, 376, 377]⟩,
   ⟨31, 20, [5, 24, 28, 33, 36, 50, 57, 59, 62, 73, 75, 76, 78, 81, 91, 98, 99, 116, 132, 135, 139, 143, 158, 166, 182, 184, 217, 219, 222, 231, 233, 236, 247, 251, 253, 258, 259, 268, 276, 296, 299, 303, 313, 315, 316, 318, 331, 333, 339, 342, 351, 372, 396]⟩,
   ⟨41, 20, [39, 52, 55, 56, 71, 86, 93, 108, 137, 155, 171, 179, 191, 196, 200, 204, 215, 279, 285, 292, 295, 325, 327, 344, 348, 365, 375, 382, 391, 393]⟩,
   ⟨61, 60, [13, 121, 210, 687, 844, 1084, 1170]⟩,
   ⟨151, 60, [136, 142, 205, 207, 379, 795, 951, 961, 973, 993, 1005, 1012, 1023, 1126]⟩,
   ⟨181, 180, [193, 798, 1560, 2127, 2419, 3183]⟩,
   ⟨331, 60, [418, 551, 664, 779, 811, 840, 930]⟩,
   ⟨241, 24, [166, 210, 219, 316, 406, 459]⟩,
   ⟨97, 48, [450, 601, 930]⟩,
   ⟨43, 42, [76, 241, 436, 481, 601, 676, 721]⟩,
   ⟨71, 420, [361, 841, 6841, 7561]⟩,
   ⟨631, 180, [556, 841]⟩,
   ⟨211, 420, [5161]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem valid43 : ValidRows 43 20 5040 rows43 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private theorem covers43 : MaskFull 20 5040 rows43 := by decide +kernel

private def small43 : List (List ℕ) := [[5, 7, 13, 13, 11, 23, 107, 7, 7, 5, 5, 13, 11, 13, 7, 7, 13, 11, 11, 5, 5, 7, 7, 11, 29, 13, 11, 31, 7, 5, 5, 11], [13, 13, 17, 23, 29, 13, 17, 7, 37, 17, 7, 19, 11, 11, 13, 11, 11, 19, 11, 11], [17, 7, 7, 7, 7, 37, 13, 11, 13, 13, 37, 13, 13, 19, 53, 7, 7, 7, 7, 19], [19, 7, 13, 29, 13, 13, 37, 13, 7, 19, 13, 23, 11, 41, 23, 7, 13, 13, 13, 11]]

private theorem initial43 :
    ∀ a : Fin 4, ∀ b : Fin 16, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*43-1)/8 → smallCheck 43 small43 a.val b.val c.val := by
  decide +kernel

private theorem odd43 :
    ∀ N : Fin 130, oddScan 43 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude43 {n k N v : ℕ} (hn : n = 43*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=43 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd43 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 10 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid43
      (mask_cover (by decide) (by decide) valid43 covers43) hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial43 (by omega) (by omega) hn (by omega) hq hd hb hl hs

/-- No suffix works for any exponent with odd part between 27 and 43. -/
theorem no_middle_odd_part {m n k N v : ℕ} (hm : 27 ≤ m) (hm' : m ≤ 43)
    (hmo : Odd m) (hn : n = m*2^v) (hN : 3 ≤ N) (hk0 : 1 ≤ k)
    (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  interval_cases m <;> norm_num [Nat.odd_iff] at hmo
  all_goals first
    | exact exclude27 hn hN hk0 hk hp hs
    | exact exclude29 hn hN hk0 hk hp hs
    | exact exclude31 hn hN hk0 hk hp hs
    | exact exclude33 hn hN hk0 hk hp hs
    | exact exclude35 hn hN hk0 hk hp hs
    | exact exclude37 hn hN hk0 hk hp hs
    | exact exclude39 hn hN hk0 hk hp hs
    | exact exclude41 hn hN hk0 hk hp hs
    | exact exclude43 hn hN hk0 hk hp hs

private def Unexcluded (n : ℕ) : Prop :=
  ∀ m v : ℕ, 27 ≤ m → m ≤ 43 → Odd m → n ≠ m*2^v

private def ManyObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    Unexcluded n

def H1 : Prop := ManyObstruction

theorem many_obstruction : H1 := by
  intro n k N _ hN hk hp hs m v hm hm' hmo hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact no_middle_odd_part hm hm' hmo hn hN hl (by omega) hp hs

def H2 : Prop :=
  ManyObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    Unexcluded n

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
  refine ⟨main many_obstruction, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R22
