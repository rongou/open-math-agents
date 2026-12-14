import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Cyclic modular certificates exclude every exponent whose odd part is
one of 9, 11, 13, 15, 17, 19, 21, 23 or 25. -/

-- Dyadic length and cyclic-window arguments adapted from @damred,
-- https://github.com/lefttosolve2/open-math-agents/pull/260131.

namespace OMA.R_OeisA230718_conjecture_R1_H1_R19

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

private def fast (p e x : ℕ) : ZMod p := ((binaryMod p x e 9 : ℕ) : ZMod p)

private theorem fast_spec {p e x : ℕ} (he : e < 512) : fast p e x = (x : ZMod p)^e := by
  simpa only [fast, Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr (binaryMod_spec p x e 9 he)

private def fastWindow (p e l : ℕ) : ZMod p :=
  ∑ i ∈ range l, fast p e i

private theorem fastWindow_spec {p e l : ℕ} (he : e < 512) :
    fastWindow p e l = window p e 0 l := by
  simp only [fastWindow,window,zero_add,fast_spec he]

private def avoid (p e l : ℕ) : ℕ → ℕ → ZMod p → Bool
  | 0, _, _ => true
  | t+1, x, w =>
      let y : ZMod p := fast p e (x+l)
      if w = y then false
      else avoid p e l t (x+1) (w - fast p e x + y)

private theorem avoid_spec {p e l t x : ℕ} (he : e < 512)
    (h : avoid p e l t x (window p e x l) = true) {j : ℕ} (hj : j < t) :
    window p e (x+j) l ≠ ((x+j+l : ℕ) : ZMod p)^e := by
  induction t generalizing x j with
  | zero => omega
  | succ t ih =>
      simp only [avoid,fast_spec he] at h
      split at h
      · contradiction
      · rename_i hne
        cases j with
        | zero => simpa only [add_zero] using hne
        | succ j =>
            rw [← window_step] at h
            rw [show x+j.succ = x+1+j by omega]
            exact ih h (show j < t by omega)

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
  rw [fastWindow_spec hfast] at havo
  have hh := avoid_spec hfast havo hx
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
  bits : ℕ
  tags : List ℕ

private def tagMask : List ℕ → ℕ
  | [] => 0
  | t::ts => (2^t) ||| tagMask ts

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
  row.bits = tagMask row.tags ∧ row.tags.all (fun i => decide (checkTag m K row.p i)) = true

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
  obtain ⟨hp,hT,hTP,hpow,hbits,hchecks⟩ := get_valid hvalid hr
  let r := (v-5)%row.period
  have hmod : a%row.period = r := Nat.mod_mod_of_dvd _ hTP
  change row.bits.testBit (2*J*(a%row.period)+t) = true at ha
  rw [hmod,hbits,tagMask_spec] at ha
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

private def rows9 : List Row :=
[   ⟨11, 20, 0x8001435002800182c790, [4, 7, 8, 9, 10, 14, 15, 17, 23, 24, 39, 41, 52, 54, 56, 57, 62, 64, 79]⟩,
   ⟨31, 20, 0x2b022888106e8c752809, [0, 3, 11, 13, 16, 18, 20, 21, 22, 26, 27, 31, 33, 34, 35, 37, 38, 44, 51, 55, 59, 61, 65, 72, 73, 75, 77]⟩,
   ⟨41, 20, 0x48c0421451000000000, [36, 40, 42, 46, 48, 53, 58, 66, 67, 71, 74]⟩,
   ⟨61, 60, 0x10508000a801600000021070000088003008002200301004080050081006, [1, 2, 12, 19, 28, 30, 43, 50, 60, 68, 69, 81, 85, 99, 108, 109, 123, 127, 148, 149, 150, 156, 161, 189, 190, 192, 203, 205, 207, 223, 228, 230, 236]⟩,
   ⟨151, 60, 0x400000060000020800440000000400000000000000000000000022000000, [25, 29, 130, 162, 166, 179, 185, 209, 210, 238]⟩,
   ⟨331, 60, 0x2000000000100000200000000000000000000410000000800000000040, [6, 47, 76, 82, 165, 188, 229]⟩,
   ⟨241, 24, 0x80434001c222004370400222, [1, 5, 9, 22, 28, 29, 30, 32, 33, 38, 49, 53, 57, 62, 63, 64, 78, 80, 81, 86, 95]⟩,
   ⟨109, 36, 0x10002041400090003041c000000000400000, [22, 62, 63, 64, 70, 76, 77, 92, 95, 110, 112, 118, 125, 140]⟩,
   ⟨181, 180, 0x10000000000000000000800020000000000000008000000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000, [285, 460, 543, 605, 623, 700]⟩,
   ⟨433, 72, 0x200000000000300010000000800000000000000000000000300000014000, [14, 16, 44, 45, 143, 172, 188, 189, 237]⟩,
   ⟨29, 84, 0x200010008000200000000000200000000000000000008000000000008000200000008000000000000000, [63, 93, 111, 159, 237, 285, 303, 316, 333]⟩,
   ⟨43, 42, 0x200010000000008010000000000000200000, [21, 76, 87, 124, 141]⟩,
   ⟨71, 420, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000, [45, 1372]⟩,
   ⟨113, 84, 0x10000000000010000000000010000000000000000000000000000000000000008000, [15, 172, 220, 268]⟩,
   ⟨127, 42, 0x8000000000, [39]⟩]

set_option maxRecDepth 8192 in
private theorem valid9 : ValidRows 9 4 2520 rows9 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers9 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 4,
      covered 4 rows9 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period9 :
    ∀ a : Fin 2520, ∀ t : Fin 4, covered 4 rows9 a.val t.val = true := by
  intro a t
  have h := covers9 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 4 rows9 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small9 : List (List ℕ) :=
  [[5, 23, 29, 37, 13, 11],
   [41, 23, 17, 23],
   [17, 23, 23, 31],
   [61, 23, 67, 11]]

private theorem initial9 :
    ∀ a : Fin 4, ∀ b : Fin 3, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*9-1)/8 → smallCheck 9 small9 a.val b.val c.val := by
  decide +kernel

private theorem odd9 :
    ∀ N : Fin 28, oddScan 9 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude9 {n k N v : ℕ} (hn : n = 9*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=9 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd9 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 2 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid9 period9 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial9 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows11 : List Row :=
[   ⟨7, 6, 0x3882e0, [5, 6, 7, 9, 15, 19, 20, 21]⟩,
   ⟨13, 12, 0x401c1c016c09, [0, 3, 10, 11, 13, 14, 16, 26, 27, 28, 34, 35, 36, 46]⟩,
   ⟨19, 18, 0x821001870111420000, [17, 22, 24, 28, 32, 40, 41, 42, 47, 48, 60, 65, 71]⟩,
   ⟨73, 18, 0x410116404004011100, [8, 12, 16, 26, 38, 46, 49, 50, 52, 56, 64, 70]⟩,
   ⟨37, 36, 0x2000001000040001040000002002000004, [2, 25, 37, 66, 72, 90, 108, 133]⟩,
   ⟨109, 36, 0x40000000002804002000000000000800010, [4, 23, 73, 86, 95, 97, 138]⟩,
   ⟨241, 24, 0x40000000000000000, [66]⟩,
   ⟨11, 20, 0x46000000420002, [1, 17, 22, 49, 50, 54]⟩,
   ⟨31, 20, 0x20000002000040000, [18, 37, 65]⟩,
   ⟨61, 60, 0x2000000000002000000000002000000000000000000000004000000000, [38, 133, 181, 229]⟩,
   ⟨41, 20, 0x400000020, [5, 34]⟩,
   ⟨181, 180, 0x4000000000000000000000000000000000004000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [433, 566, 710]⟩,
   ⟨151, 60, 0x40000000000000000000000040000000000000000, [66, 162]⟩]

set_option maxRecDepth 8192 in
private theorem valid11 : ValidRows 11 4 2520 rows11 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers11 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 4,
      covered 4 rows11 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period11 :
    ∀ a : Fin 2520, ∀ t : Fin 4, covered 4 rows11 a.val t.val = true := by
  intro a t
  have h := covers11 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 4 rows11 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small11 : List (List ℕ) :=
  [[5, 7, 13, 19, 11, 11, 31, 19],
   [13, 29, 17, 7],
   [17, 19, 31, 7],
   [7, 7, 13, 11]]

private theorem initial11 :
    ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*11-1)/8 → smallCheck 11 small11 a.val b.val c.val := by
  decide +kernel

private theorem odd11 :
    ∀ N : Fin 34, oddScan 11 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude11 {n k N v : ℕ} (hn : n = 11*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=11 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd11 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 2 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid11 period11 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial11 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows13 : List Row :=
[   ⟨7, 6, 0x9e003608, [3, 9, 10, 12, 13, 25, 26, 27, 28, 31]⟩,
   ⟨13, 12, 0xd008d40c4c01dc8091, [0, 4, 7, 15, 18, 19, 20, 22, 23, 24, 34, 35, 38, 42, 43, 50, 52, 54, 55, 59, 68, 70, 71]⟩,
   ⟨19, 18, 0x604850101300104140210021, [0, 5, 16, 21, 30, 32, 38, 44, 56, 57, 60, 68, 76, 78, 83, 86, 93, 94]⟩,
   ⟨73, 18, 0x61130126260000010000104940, [6, 8, 11, 14, 20, 40, 65, 66, 69, 73, 74, 77, 80, 88, 89, 92, 96, 101, 102]⟩,
   ⟨37, 36, 0x8000000004002000000000100000000000008801200020000, [17, 33, 36, 47, 51, 104, 145, 158, 195]⟩,
   ⟨109, 36, 0x20060200008000000000000000400000000000002, [1, 58, 123, 141, 149, 150, 161]⟩,
   ⟨11, 20, 0x10000003224002220031420220204, [2, 9, 17, 21, 29, 34, 36, 40, 41, 53, 57, 61, 74, 77, 81, 84, 85, 112]⟩,
   ⟨41, 20, 0x20c20220000011004000000000020, [5, 50, 60, 64, 89, 93, 101, 106, 107, 113]⟩,
   ⟨31, 20, 0x800000400200204000c00, [10, 11, 26, 33, 45, 58, 83]⟩,
   ⟨61, 60, 0x10000000000000000010000000000000000020000000800000000000200000000000000002000010000, [16, 37, 105, 155, 185, 256, 328]⟩,
   ⟨151, 60, 0x200000000000000800000000002000000000000000000000000000000000002000000000220000000000000000, [65, 69, 109, 253, 299, 357]⟩,
   ⟨181, 180, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000, [218, 612]⟩,
   ⟨331, 60, 0x400000000000000001000000000000000000000000000000000, [132, 202]⟩,
   ⟨241, 24, 0x1000000000, [36]⟩,
   ⟨433, 72, 0x1000010000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [348, 376, 396]⟩,
   ⟨29, 84, 0x1000000000000000000000000000000000001000000000000000000000000000000000001000000000010000000000000000000000, [88, 132, 276, 420]⟩,
   ⟨71, 420, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [348, 448, 1168, 1888, 2248]⟩,
   ⟨113, 84, 0x1000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000, [304, 492]⟩,
   ⟨127, 42, 0x10000, [16]⟩,
   ⟨211, 420, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [708]⟩,
   ⟨281, 420, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1068]⟩]

set_option maxRecDepth 8192 in
private theorem valid13 : ValidRows 13 6 2520 rows13 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers13 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 6,
      covered 6 rows13 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period13 :
    ∀ a : Fin 2520, ∀ t : Fin 6, covered 6 rows13 a.val t.val = true := by
  intro a t
  have h := covers13 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 6 rows13 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small13 : List (List ℕ) :=
  [[5, 7, 13, 13, 11, 23, 37, 7],
   [13, 13, 17, 19, 19, 13],
   [17, 7, 7, 7, 7, 41],
   [31, 7, 13, 29, 13, 13]]

private theorem initial13 :
    ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*13-1)/8 → smallCheck 13 small13 a.val b.val c.val := by
  decide +kernel

private theorem odd13 :
    ∀ N : Fin 40, oddScan 13 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude13 {n k N v : ℕ} (hn : n = 13*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=13 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd13 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 3 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid13 period13 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial13 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows15 : List Row :=
[   ⟨19, 18, 0x5ce6cc0ed1211100884b8874031, [0, 4, 5, 14, 16, 17, 18, 23, 27, 28, 29, 31, 34, 39, 43, 52, 56, 60, 65, 68, 72, 74, 75, 77, 78, 79, 86, 87, 90, 91, 93, 94, 97, 98, 99, 102, 103, 104, 106]⟩,
   ⟨73, 18, 0xa30801d008004eff22a44000046, [1, 2, 6, 26, 30, 33, 35, 37, 41, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 58, 71, 80, 82, 83, 84, 95, 100, 101, 105, 107]⟩,
   ⟨37, 36, 0x112221000000000110208b688001122210000800000002201988, [3, 7, 8, 11, 12, 21, 25, 59, 76, 81, 85, 89, 92, 96, 111, 115, 117, 118, 120, 121, 123, 127, 133, 140, 144, 184, 189, 193, 197, 200, 204]⟩,
   ⟨109, 36, 0x10000680000040001000100000000000000000000000182600, [9, 10, 13, 19, 20, 116, 132, 150, 175, 177, 178, 196]⟩,
   ⟨433, 72, 0x8000040001000000000100000c2000004101408000000000000000000000000500000000010002006200015100000000, [32, 36, 38, 40, 57, 61, 62, 73, 88, 128, 130, 231, 238, 240, 248, 254, 277, 282, 283, 304, 344, 362, 383]⟩,
   ⟨43, 42, 0x10a0881061fc0000761000000028280000744a200002699408850050600010, [4, 21, 22, 28, 30, 40, 42, 47, 51, 58, 60, 63, 64, 67, 69, 70, 73, 93, 97, 99, 102, 106, 108, 109, 110, 131, 133, 139, 141, 172, 177, 178, 180, 181, 182, 202, 203, 204, 205, 206, 207, 208, 213, 214, 220, 227, 231, 237, 239, 244]⟩,
   ⟨127, 42, 0x840000600020801004b808803440608040000408004006200007001008003, [0, 1, 15, 24, 36, 37, 38, 57, 61, 62, 74, 87, 94, 114, 123, 129, 130, 138, 142, 144, 145, 155, 159, 167, 168, 169, 171, 174, 184, 195, 201, 217, 218, 238, 243]⟩,
   ⟨29, 84, 0x20000000100000000000400001000d000000200000010000800000488000840002000000000000000000600014000000000010800010000000000000000004, [2, 76, 95, 100, 146, 148, 165, 166, 241, 258, 263, 279, 283, 286, 311, 328, 357, 384, 386, 387, 400, 422, 468, 501]⟩,
   ⟨113, 84, 0xc0000000000000000000000000010000000080000001040000000000000000040000000000000800000000000008000000004000000040000000002000000, [25, 66, 98, 135, 191, 246, 318, 324, 355, 388, 498, 499]⟩,
   ⟨337, 42, 0x4004000004008400004000400081000500084000000000020c000000, [26, 27, 33, 78, 83, 96, 98, 112, 119, 134, 150, 170, 175, 186, 210, 222]⟩,
   ⟨71, 420, 0x400000000000000000000000000000000000000000005000000000000000000000000010000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000400000000000000000000000000000000000000000001000000080000000000000000010000000000000000000000000000000000, [136, 211, 240, 418, 527, 922, 998, 1144, 1360, 1510, 1648, 1929, 1930, 2152, 2256, 2258, 2434]⟩,
   ⟨211, 420, 0x400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000400000000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [352, 417, 502, 715, 1006, 1864, 2014]⟩,
   ⟨151, 60, 0x400600000005800000090200000000800000004000000005000000094000000000000000080000000004800000, [23, 26, 67, 134, 136, 139, 168, 170, 206, 239, 273, 280, 283, 311, 312, 314, 345, 346, 358]⟩,
   ⟨181, 180, 0x10000000000000000000000000000800000000000000000000000004000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000001000000, [24, 62, 602, 710, 815, 928]⟩,
   ⟨421, 420, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [921]⟩]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private theorem valid15 : ValidRows 15 6 2520 rows15 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers15 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 6,
      covered 6 rows15 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period15 :
    ∀ a : Fin 2520, ∀ t : Fin 6, covered 6 rows15 a.val t.val = true := by
  intro a t
  have h := covers15 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 6 rows15 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small15 : List (List ℕ) :=
  [[5, 23, 19, 19, 13, 29, 41, 19, 19, 5],
   [19, 19, 17, 19, 19, 29],
   [17, 19, 19, 19, 37, 47],
   [19, 19, 19, 29, 19, 23]]

private theorem initial15 :
    ∀ a : Fin 4, ∀ b : Fin 5, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*15-1)/8 → smallCheck 15 small15 a.val b.val c.val := by
  decide +kernel

private theorem odd15 :
    ∀ N : Fin 46, oddScan 15 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude15 {n k N v : ℕ} (hn : n = 15*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=15 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd15 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 3 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid15 period15 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial15 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows17 : List Row :=
[   ⟨7, 6, 0x8318c8021e80, [7, 9, 10, 11, 12, 17, 27, 30, 31, 35, 36, 40, 41, 47]⟩,
   ⟨13, 12, 0x2440211c410c5001364ca019, [0, 3, 4, 13, 15, 18, 19, 22, 25, 26, 28, 29, 32, 44, 46, 50, 51, 56, 62, 66, 67, 68, 72, 77, 86, 90, 93]⟩,
   ⟨19, 18, 0x42013804106006005c00141504500800010, [4, 23, 32, 34, 38, 44, 46, 48, 54, 56, 70, 71, 72, 74, 85, 86, 97, 98, 104, 110, 119, 120, 121, 124, 133, 138]⟩,
   ⟨73, 18, 0x504602041688600002032200203716146, [1, 2, 6, 8, 13, 14, 16, 20, 21, 22, 24, 25, 33, 45, 49, 52, 53, 61, 81, 82, 87, 91, 93, 94, 96, 102, 109, 117, 118, 122, 128, 130]⟩,
   ⟨37, 36, 0x100000008000000000104000080000000001004000100000000012018000048000000000, [39, 42, 63, 64, 73, 76, 116, 134, 144, 187, 206, 212, 255, 284]⟩,
   ⟨109, 36, 0x48000000003000000001000000a000000020008200000000000000200000002000000000, [37, 69, 129, 135, 149, 181, 183, 208, 244, 245, 283, 286]⟩,
   ⟨241, 24, 0x10000000040000000020100210010000240000000000, [42, 45, 64, 76, 81, 92, 101, 138, 172]⟩,
   ⟨433, 72, 0x10000000000200004000000000000000000010020100000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000, [213, 380, 389, 400, 482, 501, 544]⟩,
   ⟨31, 20, 0x1280400802c000080000080020c0000020400, [10, 17, 42, 43, 49, 63, 87, 106, 107, 109, 119, 130, 139, 141, 144]⟩,
   ⟨11, 20, 0x80002000010020000200000000000000000000, [81, 101, 112, 133, 151]⟩,
   ⟨41, 20, 0x800200008002000080010c040001002400000020, [5, 34, 37, 48, 66, 74, 75, 80, 95, 113, 127, 145, 159]⟩,
   ⟨61, 60, 0x20000000008000080000000000000000000000000000000000000000000000000000000000000000000000000000010000, [16, 331, 351, 389]⟩,
   ⟨151, 60, 0x8000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [333, 375]⟩,
   ⟨181, 180, 0x8000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [717, 1058, 1143]⟩,
   ⟨331, 60, 0x4000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000004, [2, 176, 458]⟩,
   ⟨29, 84, 0x200000000000000000000000000000000000000000000000200000000000000000000000000000000000, [141, 333]⟩,
   ⟨43, 42, 0x200000000000200000000000000000000000000000000000000000000000, [189, 237]⟩,
   ⟨71, 420, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1965]⟩,
   ⟨113, 84, 0x200000000000, [45]⟩,
   ⟨127, 42, 0x200000000000000000000000, [93]⟩]

set_option maxRecDepth 8192 in
private theorem valid17 : ValidRows 17 8 2520 rows17 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers17 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 8,
      covered 8 rows17 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period17 :
    ∀ a : Fin 2520, ∀ t : Fin 8, covered 8 rows17 a.val t.val = true := by
  intro a t
  have h := covers17 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 8 rows17 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small17 : List (List ℕ) :=
  [[5, 7, 13, 37, 11, 11, 41, 19, 7, 5, 5, 13],
   [13, 19, 17, 7, 19, 13, 7, 7],
   [17, 23, 41, 7, 7, 11, 13, 11],
   [7, 7, 13, 11, 37, 13, 31, 7]]

private theorem initial17 :
    ∀ a : Fin 4, ∀ b : Fin 6, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*17-1)/8 → smallCheck 17 small17 a.val b.val c.val := by
  decide +kernel

private theorem odd17 :
    ∀ N : Fin 52, oddScan 17 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude17 {n k N v : ℕ} (hn : n = 17*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=17 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd17 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 4 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid17 period17 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial17 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows19 : List Row :=
[   ⟨7, 6, 0x21e808318c8, [3, 6, 7, 11, 12, 16, 17, 23, 31, 33, 34, 35, 36, 41]⟩,
   ⟨13, 12, 0xb4402314c304f0013748c211, [0, 4, 9, 14, 15, 19, 22, 24, 25, 26, 28, 29, 32, 44, 45, 46, 47, 50, 56, 57, 62, 63, 66, 68, 72, 73, 77, 86, 90, 92, 93, 95]⟩,
   ⟨19, 18, 0x4048082022456000400001440040200002, [1, 21, 30, 42, 46, 48, 70, 85, 86, 88, 90, 94, 97, 101, 109, 115, 123, 126, 134]⟩,
   ⟨73, 18, 0x40201060010108015c00052408200c480401, [0, 10, 19, 22, 26, 27, 37, 43, 50, 53, 56, 58, 74, 75, 76, 78, 80, 91, 96, 104, 117, 118, 124, 133, 142]⟩,
   ⟨37, 36, 0x10008000200000010000000020098000100000000000002000000000102100, [8, 13, 20, 61, 116, 135, 136, 139, 149, 184, 213, 231, 244]⟩,
   ⟨109, 36, 0x18000000400000000000002008110000000000000000000000000200002008000000020, [5, 39, 49, 69, 172, 176, 183, 193, 250, 279, 280]⟩,
   ⟨241, 24, 0x8100082010014000040000088000000010044000102004, [2, 13, 20, 38, 42, 52, 87, 91, 114, 134, 136, 148, 157, 163, 176, 183]⟩,
   ⟨433, 72, 0x2000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000, [266, 394, 445]⟩,
   ⟨11, 20, 0x810000000110500000000000011000008050100, [8, 16, 18, 27, 48, 52, 104, 106, 112, 116, 148, 155]⟩,
   ⟨31, 20, 0x40404000020080014000c000000000000200c, [2, 3, 13, 66, 67, 82, 84, 99, 109, 130, 138, 146]⟩,
   ⟨41, 20, 0x200800040000000125000000040400000000, [34, 42, 72, 74, 77, 80, 114, 131, 141]⟩,
   ⟨61, 60, 0x40000000000000000000000000000002000000000000000010000000000080000000000000000000400, [10, 91, 136, 205, 330]⟩,
   ⟨181, 180, 0x100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000040000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000040000000000000000000000000004000000000000000000000000, [98, 210, 283, 578, 690, 859, 1170, 1424]⟩,
   ⟨331, 60, 0x80000000000000000000000000000000000000000000004000000000000000000000000000000000000100000, [20, 170, 355]⟩,
   ⟨29, 84, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000, [40, 136, 520]⟩,
   ⟨71, 420, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1960]⟩,
   ⟨113, 84, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000, [328]⟩,
   ⟨127, 42, 0x10000000000000000000000000000000000000000000000000000000000, [232]⟩,
   ⟨421, 420, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2440]⟩]

set_option maxRecDepth 8192 in
private theorem valid19 : ValidRows 19 8 2520 rows19 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers19 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 8,
      covered 8 rows19 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period19 :
    ∀ a : Fin 2520, ∀ t : Fin 8, covered 8 rows19 a.val t.val = true := by
  intro a t
  have h := covers19 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 8 rows19 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small19 : List (List ℕ) :=
  [[5, 7, 13, 13, 13, 11, 37, 7, 7, 5, 5, 13, 13, 13],
   [13, 13, 17, 19, 41, 13, 17, 7],
   [17, 7, 7, 7, 7, 29, 13, 11],
   [47, 7, 13, 11, 13, 13, 37, 13]]

private theorem initial19 :
    ∀ a : Fin 4, ∀ b : Fin 7, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*19-1)/8 → smallCheck 19 small19 a.val b.val c.val := by
  decide +kernel

private theorem odd19 :
    ∀ N : Fin 58, oddScan 19 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude19 {n k N v : ℕ} (hn : n = 19*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=19 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd19 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 4 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid19 period19 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial19 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows21 : List Row :=
[   ⟨19, 18, 0xc5c4ef6d8c30d2d3106181050808086483828534d0231, [0, 4, 5, 9, 16, 18, 19, 22, 24, 25, 28, 30, 35, 37, 43, 44, 45, 51, 54, 57, 58, 63, 71, 79, 84, 86, 92, 99, 100, 105, 106, 112, 116, 117, 120, 122, 123, 125, 128, 130, 131, 136, 137, 142, 143, 147, 148, 150, 151, 153, 154, 156, 157, 158, 159, 161, 162, 163, 166, 170, 171, 172, 174, 178, 179]⟩,
   ⟨73, 18, 0x1a1b008021cd0404800004d2f7f0e2027845000000406, [1, 2, 10, 36, 38, 42, 47, 48, 49, 50, 53, 61, 65, 66, 67, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 88, 90, 91, 94, 115, 118, 126, 132, 134, 135, 138, 139, 140, 145, 155, 164, 165, 167, 168, 173, 175, 176]⟩,
   ⟨37, 36, 0x202010124202080000000000000001010408280a2f88820001012420229080300080000000008002020810d948, [3, 6, 8, 11, 12, 14, 15, 20, 27, 33, 41, 55, 95, 108, 109, 119, 124, 127, 129, 133, 141, 146, 149, 152, 160, 177, 183, 187, 191, 192, 193, 194, 195, 197, 201, 203, 211, 213, 219, 226, 232, 240, 307, 313, 321, 326, 329, 332, 340, 349, 357]⟩,
   ⟨109, 36, 0x202041984820000010080000508100140002000001000000000000020000210800018100220000, [17, 21, 32, 39, 40, 59, 64, 69, 89, 144, 169, 186, 188, 200, 207, 212, 214, 235, 244, 269, 275, 278, 283, 284, 287, 288, 294, 301, 309]⟩,
   ⟨11, 20, 0x120100021006042031c61260002390000010105204580003c2, [1, 6, 7, 8, 9, 27, 28, 30, 34, 41, 44, 46, 52, 60, 84, 87, 88, 89, 93, 109, 110, 113, 116, 121, 122, 126, 127, 128, 132, 133, 141, 146, 153, 154, 164, 169, 184, 193, 196]⟩,
   ⟨31, 20, 0x84ee21c480c85e0a100001910802a0092c0a003205820400, [10, 17, 23, 24, 26, 33, 36, 37, 49, 51, 58, 59, 61, 64, 67, 77, 79, 81, 91, 96, 100, 103, 104, 124, 129, 131, 137, 138, 139, 140, 142, 147, 150, 151, 159, 162, 166, 167, 168, 173, 177, 178, 179, 181, 182, 183, 186, 191]⟩,
   ⟨41, 20, 0x450000c000021000000a49464144414a08005040020000800, [11, 29, 42, 48, 50, 63, 69, 71, 74, 76, 82, 86, 90, 92, 98, 101, 102, 106, 108, 111, 114, 117, 119, 144, 149, 170, 171, 188, 190, 194]⟩,
   ⟨61, 60, 0x800801000000100004000000000000000002200000000810040028000002100080000000000800000000000000000000001000001010003000000000000000000000400100000000000000, [56, 70, 156, 157, 172, 180, 204, 299, 343, 356, 361, 387, 389, 402, 412, 419, 453, 457, 530, 548, 576, 587, 599]⟩,
   ⟨151, 60, 0x8000001020000000000000000000000000000000000000000000800004000000000100020000000400000002000000104000000080002000, [13, 31, 62, 68, 97, 130, 161, 176, 218, 239, 413, 420, 447]⟩,
   ⟨181, 180, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000001000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [416, 456, 580, 997, 1466]⟩,
   ⟨331, 60, 0x100000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000, [143, 336, 507, 536]⟩,
   ⟨241, 24, 0x4850200000000020000200002084020810000000004000000000000080, [7, 62, 100, 107, 113, 122, 127, 133, 153, 173, 213, 220, 222, 227, 230]⟩,
   ⟨433, 72, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061000000000000000000002000, [13, 96, 101, 102, 110, 456]⟩,
   ⟨127, 42, 0x20020200000000008000000000004020020200000000008000000000004020020200000004028000000000000008020200000004, [2, 33, 41, 51, 111, 113, 122, 153, 161, 173, 182, 231, 273, 281, 293, 302, 351, 393, 401, 413]⟩,
   ⟨211, 420, 0x4000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000020000000000000, [53, 221, 1202, 1473, 1622, 2013, 2021, 2621, 3231, 3422, 3602]⟩,
   ⟨71, 420, 0x4000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000, [213, 473, 831, 1073, 1431, 2613, 3273, 3873, 4022]⟩,
   ⟨281, 420, 0x4000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2453, 2873, 3002]⟩,
   ⟨421, 420, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [653]⟩]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private theorem valid21 : ValidRows 21 10 2520 rows21 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers21 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 10,
      covered 10 rows21 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period21 :
    ∀ a : Fin 2520, ∀ t : Fin 10, covered 10 rows21 a.val t.val = true := by
  intro a t
  have h := covers21 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 10 rows21 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small21 : List (List ℕ) :=
  [[5, 23, 19, 19, 11, 11, 31, 19, 17, 5, 5, 17, 11, 13],
   [19, 19, 17, 19, 19, 47, 17, 19, 17, 17],
   [17, 19, 19, 19, 11, 41, 19, 23, 41, 37],
   [19, 19, 19, 11, 19, 23, 11, 23, 11, 19]]

private theorem initial21 :
    ∀ a : Fin 4, ∀ b : Fin 7, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*21-1)/8 → smallCheck 21 small21 a.val b.val c.val := by
  decide +kernel

private theorem odd21 :
    ∀ N : Fin 64, oddScan 21 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude21 {n k N v : ℕ} (hn : n = 21*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=21 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd21 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 5 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid21 period21 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial21 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows23 : List Row :=
[   ⟨7, 6, 0x60c183210207880, [7, 11, 12, 13, 14, 21, 28, 33, 36, 37, 43, 44, 50, 51, 57, 58]⟩,
   ⟨13, 12, 0x93400841c5070c142014d84c28319, [0, 3, 4, 8, 9, 15, 17, 22, 23, 26, 31, 32, 34, 35, 38, 40, 49, 54, 56, 62, 63, 68, 69, 70, 76, 78, 82, 83, 84, 90, 95, 106, 108, 109, 112, 115]⟩,
   ⟨19, 18, 0x50268482038015111804100010005140440005040010, [4, 18, 24, 26, 42, 46, 54, 56, 60, 62, 76, 92, 98, 107, 108, 112, 116, 120, 122, 124, 135, 136, 137, 145, 151, 154, 159, 161, 162, 165, 172, 174]⟩,
   ⟨73, 18, 0x1018001250c000200067000914840208083058a1b8044, [2, 6, 15, 16, 17, 19, 20, 25, 27, 31, 32, 34, 40, 41, 47, 55, 61, 70, 75, 78, 80, 84, 87, 100, 101, 102, 105, 106, 121, 138, 139, 144, 146, 149, 152, 167, 168, 176]⟩,
   ⟨37, 36, 0xa0000000000020000000020000022020400000000020000000020020040801200000000020, [5, 45, 48, 59, 66, 77, 89, 125, 166, 173, 181, 185, 209, 245, 293, 295]⟩,
   ⟨109, 36, 0x820004000100060000000000000000020008000000000000000008000000000000002080000020008000000000, [39, 53, 79, 85, 147, 219, 233, 305, 306, 320, 338, 353, 359]⟩,
   ⟨11, 20, 0x10000020000101442002004008000231050800202001082, [1, 7, 12, 25, 33, 47, 52, 54, 60, 64, 65, 69, 87, 98, 109, 121, 126, 130, 132, 140, 161, 184]⟩,
   ⟨31, 20, 0x4400c8040820008c0000441000c00064000000000001c8400, [10, 15, 18, 19, 20, 70, 73, 74, 90, 91, 104, 110, 114, 134, 135, 139, 153, 159, 166, 175, 178, 179, 190, 194]⟩,
   ⟨41, 20, 0x80220048800422040880800010104000000c04408420000800, [11, 29, 34, 39, 46, 50, 58, 59, 86, 92, 100, 119, 127, 131, 138, 145, 149, 154, 167, 171, 174, 185, 189, 199]⟩,
   ⟨61, 60, 0x80000010000000000000400000000000000000080000000000000000000000000001010000000000000000208400000000000000040000040, [6, 30, 94, 99, 105, 172, 180, 295, 370, 424, 451]⟩,
   ⟨151, 60, 0x10000000000000002800000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000, [55, 279, 479, 481, 544]⟩,
   ⟨181, 180, 0x10000000000000000002000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000, [299, 899, 1580, 1705, 1780]⟩,
   ⟨331, 60, 0x20000000000000000000000080000000000000000000000000000000000000000000000000000000000000002000000004000000000000000000000000000000000000000000000000000, [206, 241, 499, 593]⟩,
   ⟨97, 48, 0x20000000040000000020000400000020000000040000000020000400000020000000040000000020000400000000000000040000000, [30, 94, 113, 150, 185, 214, 233, 270, 305, 334, 353, 390, 425]⟩,
   ⟨433, 72, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [454]⟩,
   ⟨29, 84, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000, [233, 425, 473, 833]⟩,
   ⟨43, 42, 0x20020000000000020020000000000000000000000000020000000000000000020000000000020000000000000000, [65, 113, 185, 293, 305, 353, 365]⟩,
   ⟨71, 420, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3905]⟩,
   ⟨113, 84, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [665]⟩,
   ⟨211, 420, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3113]⟩]

set_option maxRecDepth 8192 in
private theorem valid23 : ValidRows 23 10 5040 rows23 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers23 :
    ∀ q : Fin 84, ∀ r : Fin 60, ∀ t : Fin 10,
      covered 10 rows23 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period23 :
    ∀ a : Fin 5040, ∀ t : Fin 10, covered 10 rows23 a.val t.val = true := by
  intro a t
  have h := covers23 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 10 rows23 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small23 : List (List ℕ) :=
  [[5, 7, 13, 23, 11, 19, 31, 23, 7, 5, 5, 13, 11, 13, 23, 7],
   [13, 19, 17, 7, 19, 13, 7, 7, 31, 17],
   [17, 19, 19, 7, 7, 19, 13, 11, 13, 13],
   [7, 7, 13, 23, 19, 13, 29, 7, 7, 29]]

private theorem initial23 :
    ∀ a : Fin 4, ∀ b : Fin 8, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*23-1)/8 → smallCheck 23 small23 a.val b.val c.val := by
  decide +kernel

private theorem odd23 :
    ∀ N : Fin 70, oddScan 23 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude23 {n k N v : ℕ} (hn : n = 23*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=23 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd23 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 5 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid23 period23 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial23 (by omega) (by omega) hn (by omega) hq hd hb hl hs


private def rows25 : List Row :=
[   ⟨7, 6, 0x10201e4801830184c8, [3, 6, 7, 10, 15, 16, 24, 25, 31, 32, 43, 46, 49, 50, 51, 52, 61, 68]⟩,
   ⟨13, 12, 0x4b4b40023a145c32040f0601137c480c2911, [0, 4, 8, 11, 13, 18, 19, 27, 30, 34, 35, 36, 37, 38, 40, 41, 44, 48, 57, 58, 64, 65, 66, 67, 74, 81, 84, 85, 90, 91, 92, 94, 98, 100, 105, 107, 108, 109, 113, 126, 128, 129, 131, 134, 136, 137, 139, 142]⟩,
   ⟨19, 18, 0x60104080061c121235048001a10044201204005400044230000231, [0, 4, 5, 9, 28, 29, 33, 38, 42, 58, 60, 62, 74, 81, 84, 93, 98, 102, 112, 117, 119, 120, 135, 138, 144, 146, 148, 149, 153, 156, 161, 164, 170, 171, 172, 177, 178, 191, 198, 204, 213, 214]⟩,
   ⟨73, 18, 0x48101154060800800205980048210000820e0880100800cf25804, [2, 11, 12, 14, 17, 20, 21, 22, 23, 26, 27, 39, 48, 59, 63, 69, 70, 71, 77, 83, 100, 105, 111, 114, 127, 128, 131, 132, 134, 141, 155, 167, 173, 174, 182, 184, 186, 188, 192, 200, 207, 210]⟩,
   ⟨37, 36, 0x420200000200102000000000000520000000080300000000102004000000000400000000000000408024100000040200000000000, [45, 54, 80, 86, 89, 99, 106, 166, 206, 217, 224, 260, 261, 271, 305, 308, 310, 361, 368, 381, 405, 413, 418]⟩,
   ⟨109, 36, 0x800080000000004000800000000020800002040000000000000000800000008000200000000000000020000002000100000000000002, [1, 56, 73, 101, 165, 183, 215, 282, 289, 311, 317, 359, 374, 415, 431]⟩,
   ⟨241, 24, 0x800420914440800001000860800000004000000020918400000011400840000000004002, [1, 14, 54, 59, 70, 72, 76, 106, 111, 112, 116, 119, 125, 158, 191, 197, 198, 203, 216, 239, 246, 250, 254, 256, 260, 263, 269, 274, 287]⟩,
   ⟨433, 72, 0x8000000000000000000000000000000000000040000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000080000000000000, [55, 145, 621, 678, 831]⟩,
   ⟨31, 20, 0x800010400080000000004020800400000020a00410400080200410404020, [5, 14, 22, 28, 34, 45, 55, 70, 76, 82, 93, 95, 101, 130, 143, 149, 158, 199, 214, 220, 239]⟩,
   ⟨61, 60, 0x400000000800010400000200000000000000000004000000000000080200000000000800400000000000010400080000000000000800000000000000000000000000000000000000000004000000000000000000000000000, [110, 287, 343, 358, 364, 418, 431, 477, 487, 542, 621, 646, 652, 671, 706]⟩,
   ⟨151, 60, 0x4000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000000000000020800000000000, [47, 53, 191, 197, 527, 686]⟩,
   ⟨181, 180, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [631]⟩,
   ⟨331, 60, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000, [189, 631]⟩]

set_option maxRecDepth 8192 in
private theorem valid25 : ValidRows 25 12 2520 rows25 := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel, trivial⟩

private theorem covers25 :
    ∀ q : Fin 42, ∀ r : Fin 60, ∀ t : Fin 12,
      covered 12 rows25 (60*q.val+r.val) t.val = true := by
  intro q
  fin_cases q <;> decide +kernel

private theorem period25 :
    ∀ a : Fin 2520, ∀ t : Fin 12, covered 12 rows25 a.val t.val = true := by
  intro a t
  have h := covers25 ⟨a.val/60,by have := a.isLt; omega⟩
    ⟨a.val%60,Nat.mod_lt _ (by decide)⟩ t
  change covered 12 rows25 (60*(a.val/60)+a.val%60) t.val = true at h
  have ha : 60*(a.val/60)+a.val%60 = a.val := by
    simpa only [Nat.add_comm] using Nat.mod_add_div a.val 60
  rwa [ha] at h

private def small25 : List (List ℕ) :=
  [[5, 7, 13, 13, 13, 43, 41, 7, 7, 5, 5, 13, 13, 13, 7, 7, 13, 17],
   [13, 13, 17, 23, 31, 13, 17, 7, 17, 17, 7, 19],
   [17, 7, 7, 7, 7, 29, 13, 29, 13, 13, 29, 13],
   [19, 7, 13, 23, 13, 13, 37, 13, 7, 19, 13, 23]]

private theorem initial25 :
    ∀ a : Fin 4, ∀ b : Fin 9, ∀ c : Fin 2,
      b.val < ((if a.val=0 then 3 else 2)*25-1)/8 → smallCheck 25 small25 a.val b.val c.val := by
  decide +kernel

private theorem odd25 :
    ∀ N : Fin 76, oddScan 25 N.val N.val 0 = true := by
  decide +kernel

private theorem exclude25 {n k N v : ℕ} (hn : n = 25*2^v)
    (hN : 3 ≤ N) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hp : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  by_cases hv0 : v=0
  · have hn' : n=25 := by simpa [hv0] using hn
    rw [hn'] at hp hs
    exact odd_rejected (by decide) hN hk0 hk odd25 hp hs
  obtain ⟨q,d,hq,hd,hb,hl⟩ := length_options (by decide) (by decide) (by omega) hn hN hk hp hs
  by_cases hv : 5 ≤ v
  · have hJ : q ≤ 6 := by
      rw [if_neg (by omega : v≠1)] at hb
      exact hb
    exact full_period (by decide) valid25 period25 hv hn (by omega) hq hJ hd hl hs
  · exact initial_period initial25 (by omega) (by omega) hn (by omega) hq hd hb hl hs


/-- No suffix works for any exponent with odd part between 9 and 25. -/
theorem no_middle_odd_part {m n k N v : ℕ} (hm : 9 ≤ m) (hm' : m ≤ 25)
    (hmo : Odd m) (hn : n = m*2^v) (hN : 3 ≤ N) (hk0 : 1 ≤ k)
    (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  interval_cases m <;> norm_num [Nat.odd_iff] at hmo
  all_goals first
    | exact exclude9 hn hN hk0 hk hp hs
    | exact exclude11 hn hN hk0 hk hp hs
    | exact exclude13 hn hN hk0 hk hp hs
    | exact exclude15 hn hN hk0 hk hp hs
    | exact exclude17 hn hN hk0 hk hp hs
    | exact exclude19 hn hN hk0 hk hp hs
    | exact exclude21 hn hN hk0 hk hp hs
    | exact exclude23 hn hN hk0 hk hp hs
    | exact exclude25 hn hN hk0 hk hp hs

private def Unexcluded (n : ℕ) : Prop :=
  ∀ m v : ℕ, 9 ≤ m → m ≤ 25 → Odd m → n ≠ m*2^v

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

end OMA.R_OeisA230718_conjecture_R1_H1_R19
