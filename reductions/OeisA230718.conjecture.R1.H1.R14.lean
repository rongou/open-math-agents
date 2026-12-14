import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A periodic modulo-17 sieve for exponents with odd part seven.
For n = 7*2^v with v ≥ 4, every possible witness has one of two lengths.
Counting units modulo 17 leaves only 32 of the 136 residue classes of v. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R14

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

private def unitBit (p x : ℕ) : ℕ := if p ∣ x then 0 else 1

private theorem two_terms_eq {n k N : ℕ} (hk : k+2 = N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : (N-1)^n+(N-2)^n = N^n := by
  rw [sum_Ico_eq_sum_range,show N-k=2 by omega, show (2:ℕ)=1+1 by decide,
    sum_range_succ,sum_range_one,show k+1=N-1 by omega,show k+0=N-2 by omega,add_comm] at hs
  exact hs

private theorem units_prefix_seventeen (N : ℕ) :
    (∑ i ∈ range N, unitBit 17 i) = N-(N+16)/17 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, unitBit]
    by_cases h : 17 ∣ N
    · rw [if_pos h]
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    · rw [if_neg h]
      have hm : N%17 ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      omega

private theorem units_seventeen_interval {k N : ℕ} (hk : k ≤ N) :
    (∑ i ∈ Ico k N, unitBit 17 i) = (N-k) - ((N+16)/17-(k+16)/17) := by
  have hh := sum_range_add (unitBit 17) k (N-k)
  rw [Nat.add_sub_of_le hk,units_prefix_seventeen,units_prefix_seventeen] at hh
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

private theorem unit_power_seventeen {n : ℕ} (hn : 0 < n) (hd : 16 ∣ n) (x : ℕ) :
    x^n ≡ unitBit 17 x [MOD 17] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  by_cases hx : 17 ∣ x
  · rw [unitBit,if_pos hx,Nat.cast_pow,(ZMod.natCast_eq_zero_iff x 17).mpr hx]
    simp [zero_pow hn.ne']
  · have hz : (x:ZMod 17) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff x 17).mp h)
    obtain ⟨q,hq⟩ := hd
    rw [unitBit, if_neg hx, Nat.cast_pow, hq,pow_mul]
    have h := ZMod.pow_card_sub_one_eq_one hz
    exact (by simpa using congrArg (fun z : ZMod 17 => z^q) h)

private theorem seventeen_count {n k N : ℕ} (hn : 0 < n) (hd : 16 ∣ n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (∑ i ∈ Ico k N, unitBit 17 i) ≡ unitBit 17 N [MOD 17] := by
  have hsum : (∑ i ∈ Ico k N, i^n) ≡ ∑ i ∈ Ico k N, unitBit 17 i [MOD 17] :=
    Nat.ModEq.sum (fun i _ => unit_power_seventeen hn hd i)
  rw [hs] at hsum
  exact hsum.symm.trans (unit_power_seventeen hn hd N)

private theorem length_test_seventeen {n k N : ℕ} (hn : 0 < n) (hk : k ≤ N)
    (hd : 16 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    let l := (N-k)%289
    (l-l/17)%17 ≤ 2 := by
  let C := ∑ i ∈ Ico k N, unitBit 17 i
  let L := N-k
  let l := L%289
  have hc : C = L-((N+16)/17-(k+16)/17) := units_seventeen_interval hk
  have hb : unitBit 17 N ≤ 1 := by unfold unitBit; split <;> omega
  have hmod := seventeen_count hn hd hs
  change C%17 = (unitBit 17 N)%17 at hmod
  have hcases : L-L/17 = C ∨ L-L/17 = C+1 := by dsimp [L] at hc ⊢; omega
  have hle : (L-L/17)%17 ≤ 2 := by omega
  have he : L-L/17 = l-l/17+272*(L/289) := by dsimp [l]; omega
  change (l-l/17)%17 ≤ 2
  omega

private theorem seven_lengths {n k N v : ℕ} (hv : 4 ≤ v) (hn : n = 7*2^v)
    (hN : 3 ≤ N) (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    N-k = 8*2^v+2 ∨ N-k = 8*2^v+3 := by
  let t := (2:ℕ)^v
  change n = 7*t at hn
  have ht : 16 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hv
  have h16 : 16 ∣ n := by
    rw [hn]
    have hh : 16 ∣ t := pow_dvd_pow 2 hv
    exact dvd_mul_of_dvd_right hh 7
  have he : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 16).trans h16)
  have ho := odd_endpoint_even_exponent (by omega) he hN hk hp hs
  have hodd := Nat.odd_iff.mp ho
  have hk3 := at_least_three_of_four_dvd hN hk ((by decide : 4 ∣ 16).trans h16) hs
  have hk4 : k+4 ≤ N := by
    by_contra! hshort
    let C := ∑ i ∈ Ico k N, unitBit 17 i
    have hc : C = (N-k)-((N+16)/17-(k+16)/17) := units_seventeen_interval (by omega)
    have hc₂ : 2 ≤ C := by omega
    have hc₃ : C ≤ 3 := by omega
    have hm := seventeen_count (by omega) h16 hs
    change C % 17 = (unitBit 17 N)%17 at hm
    have hb : unitBit 17 N ≤ 1 := by unfold unitBit; split <;> omega
    rw [Nat.mod_eq_of_lt (show C < 17 by omega),
      Nat.mod_eq_of_lt (show unitBit 17 N < 17 by omega)] at hm
    omega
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

private def sieveForm (v d : ℕ) : Prop :=
  let l := (8*2^v+d)%289
  (l-l/17)%17 ≤ 2

private def survivingResidues : Finset ℕ :=
  {1,22,34,53,61,62,63,64,65,66,67,72,73,79,80,83,88,94,95,98,99,100,
    108,111,115,116,117,124,125,126,129,130}

private theorem sieve_table :
    ∀ v : Fin 136, sieveForm v.val 2 ∨ sieveForm v.val 3 → v.val ∈ survivingResidues := by
  unfold sieveForm survivingResidues
  decide +kernel

/-- The sieve leaves 32 out of 136 exponent residue classes. -/
theorem surviving_residue_count : survivingResidues.card = 32 := by decide

private theorem sieve_period (v d : ℕ) : sieveForm v d ↔ sieveForm (v%136) d := by
  have hp : (2:ℕ)^136 ≡ 1 [MOD 289] := by decide
  have he : (2:ℕ)^v ≡ 2^(v%136) [MOD 289] := by
    nth_rw 1 [← Nat.mod_add_div v 136]
    rw [pow_add,pow_mul]
    simpa using (Nat.ModEq.refl ((2:ℕ)^(v%136))).mul (hp.pow (v/136))
  have hh := ((Nat.ModEq.refl 8).mul he).add (Nat.ModEq.refl d)
  unfold sieveForm
  change (8*2^v+d)%289 = (8*2^(v%136)+d)%289 at hh
  rw [hh]

/-- At odd part seven and v ≥ 4, the dyadic exponent v must belong to
one of only 32 classes modulo 136. -/
theorem seven_exponent_sieve {n k N v : ℕ} (hv : 4 ≤ v) (hn : n = 7*2^v)
    (hN : 3 ≤ N) (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : v%136 ∈ survivingResidues := by
  have h16 : 16 ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (show 16 ∣ (2:ℕ)^v from pow_dvd_pow 2 hv) 7
  have hn0 : 0 < n := by rw [hn]; positivity
  have h := length_test_seventeen hn0 (by omega) h16 hs
  rcases seven_lengths hv hn hN hk hp hs with hlen|hlen
  · rw [hlen] at h
    exact sieve_table ⟨v%136,Nat.mod_lt _ (by decide)⟩ (Or.inl ((sieve_period v 2).mp h))
  · rw [hlen] at h
    exact sieve_table ⟨v%136,Nat.mod_lt _ (by decide)⟩ (Or.inr ((sieve_period v 3).mp h))

private def SevenSieve : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    ∀ v : ℕ, 4 ≤ v → n = 7*2^v → v%136 ∈ survivingResidues

def H1 : Prop := SevenSieve

theorem seven_sieve_test : H1 := by
  intro n k N _ hN hk hp hs v hv hn7
  have hh := (mem_Icc.mp hk).2
  exact seven_exponent_sieve hv hn7 hN (by omega) hp hs

def H2 : Prop :=
  SevenSieve →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (∀ v : ℕ, 4 ≤ v → n = 7*2^v → v%136 ∈ survivingResidues)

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
  refine ⟨main seven_sieve_test, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R14
