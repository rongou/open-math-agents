import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Sieve n = 7*2^v simultaneously at the Fermat primes 17, 257,
and 65537. Each prime bounds one affine residue of floor(v/32), and
the Chinese remainder theorem bounds their intersection without
enumerating the full period. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R15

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

private theorem units_prefix_large (N : ℕ) :
    (∑ i ∈ range N, unitBit 257 i) = N-(N+256)/257 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, unitBit]
    by_cases h : 257 ∣ N
    · rw [if_pos h]
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    · rw [if_neg h]
      have hm : N%257 ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      omega

private theorem units_large_interval {k N : ℕ} (hk : k ≤ N) :
    (∑ i ∈ Ico k N, unitBit 257 i) = (N-k) - ((N+256)/257-(k+256)/257) := by
  have hh := sum_range_add (unitBit 257) k (N-k)
  rw [Nat.add_sub_of_le hk,units_prefix_large,units_prefix_large] at hh
  rw [sum_Ico_eq_sum_range]
  omega

set_option maxRecDepth 8192 in
private theorem prime257 : Nat.Prime 257 := by decide

private theorem square_step {p i a b : ℕ}
    (h : (3:ZMod p)^(2^i) = (a:ZMod p)) (hm : a^2 ≡ b [MOD p]) :
    (3:ZMod p)^(2^(i+1)) = (b:ZMod p) := by
  rw [pow_succ (2:ℕ),pow_mul,h,← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm

set_option maxRecDepth 8192 in
private theorem prime65537 : Nat.Prime 65537 := by
  have hF : Nat.fermatNumber 4 = 65537 := by decide
  rw [← hF]
  apply Nat.pepin_primality' 4
  rw [hF,show (65537-1)/2=2^15 by decide]
  have h0 : (3:ZMod 65537)^(2^0) = ((3:ℕ):ZMod 65537) := by simp
  have h1 : (3:ZMod 65537)^(2^1) = ((9:ℕ):ZMod 65537) :=
    square_step (i := 0) h0 (by decide)
  have h2 : (3:ZMod 65537)^(2^2) = ((81:ℕ):ZMod 65537) :=
    square_step (i := 1) h1 (by decide)
  have h3 : (3:ZMod 65537)^(2^3) = ((6561:ℕ):ZMod 65537) :=
    square_step (i := 2) h2 (by decide)
  have h4 : (3:ZMod 65537)^(2^4) = ((54449:ℕ):ZMod 65537) :=
    square_step (i := 3) h3 (by decide)
  have h5 : (3:ZMod 65537)^(2^5) = ((61869:ℕ):ZMod 65537) :=
    square_step (i := 4) h4 (by decide)
  have h6 : (3:ZMod 65537)^(2^6) = ((19139:ℕ):ZMod 65537) :=
    square_step (i := 5) h5 (by decide)
  have h7 : (3:ZMod 65537)^(2^7) = ((15028:ℕ):ZMod 65537) :=
    square_step (i := 6) h6 (by decide)
  have h8 : (3:ZMod 65537)^(2^8) = ((282:ℕ):ZMod 65537) :=
    square_step (i := 7) h7 (by decide)
  have h9 : (3:ZMod 65537)^(2^9) = ((13987:ℕ):ZMod 65537) :=
    square_step (i := 8) h8 (by decide)
  have h10 : (3:ZMod 65537)^(2^10) = ((8224:ℕ):ZMod 65537) :=
    square_step (i := 9) h9 (by decide)
  have h11 : (3:ZMod 65537)^(2^11) = ((65529:ℕ):ZMod 65537) :=
    square_step (i := 10) h10 (by decide)
  have h12 : (3:ZMod 65537)^(2^12) = ((64:ℕ):ZMod 65537) :=
    square_step (i := 11) h11 (by decide)
  have h13 : (3:ZMod 65537)^(2^13) = ((4096:ℕ):ZMod 65537) :=
    square_step (i := 12) h12 (by decide)
  have h14 : (3:ZMod 65537)^(2^14) = ((65281:ℕ):ZMod 65537) :=
    square_step (i := 13) h13 (by decide)
  have h15 : (3:ZMod 65537)^(2^15) = ((65536:ℕ):ZMod 65537) :=
    square_step (i := 14) h14 (by decide)
  rw [h15,eq_neg_iff_add_eq_zero,← Nat.cast_one,← Nat.cast_add]
  exact ZMod.natCast_self 65537

private theorem unit_power_large {n : ℕ} (hn : 0 < n) (hd : 256 ∣ n) (x : ℕ) :
    x^n ≡ unitBit 257 x [MOD 257] := by
  let : Fact (Nat.Prime 257) := ⟨prime257⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  by_cases hx : 257 ∣ x
  · rw [unitBit,if_pos hx,Nat.cast_pow,(ZMod.natCast_eq_zero_iff x 257).mpr hx]
    simp [zero_pow hn.ne']
  · have hz : (x:ZMod 257) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff x 257).mp h)
    obtain ⟨q,hq⟩ := hd
    rw [unitBit, if_neg hx, Nat.cast_pow, hq,pow_mul]
    have h := ZMod.pow_card_sub_one_eq_one hz
    exact (by simpa using congrArg (fun z : ZMod 257 => z^q) h)

private theorem large_count {n k N : ℕ} (hn : 0 < n) (hd : 256 ∣ n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (∑ i ∈ Ico k N, unitBit 257 i) ≡ unitBit 257 N [MOD 257] := by
  have hsum : (∑ i ∈ Ico k N, i^n) ≡ ∑ i ∈ Ico k N, unitBit 257 i [MOD 257] :=
    Nat.ModEq.sum (fun i _ => unit_power_large hn hd i)
  rw [hs] at hsum
  exact hsum.symm.trans (unit_power_large hn hd N)

private theorem length_test_large {n k N : ℕ} (hn : 0 < n) (hk : k ≤ N)
    (hd : 256 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    let l := (N-k)%66049
    (l-l/257)%257 ≤ 2 := by
  let C := ∑ i ∈ Ico k N, unitBit 257 i
  let L := N-k
  let l := L%66049
  have hc : C = L-((N+256)/257-(k+256)/257) := units_large_interval hk
  have hb : unitBit 257 N ≤ 1 := by unfold unitBit; split <;> omega
  have hmod := large_count hn hd hs
  change C%257 = (unitBit 257 N)%257 at hmod
  have hcases : L-L/257 = C ∨ L-L/257 = C+1 := by dsimp [L] at hc ⊢; omega
  have hle : (L-L/257)%257 ≤ 2 := by omega
  have he : L-L/257 = l-l/257+65792*(L/66049) := by dsimp [l]; omega
  change (l-l/257)%257 ≤ 2
  omega

private theorem units_prefix_largest (N : ℕ) :
    (∑ i ∈ range N, unitBit 65537 i) = N-(N+65536)/65537 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, unitBit]
    by_cases h : 65537 ∣ N
    · rw [if_pos h]
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    · rw [if_neg h]
      have hm : N%65537 ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      omega

private theorem units_largest_interval {k N : ℕ} (hk : k ≤ N) :
    (∑ i ∈ Ico k N, unitBit 65537 i) = (N-k) - ((N+65536)/65537-(k+65536)/65537) := by
  have hh := sum_range_add (unitBit 65537) k (N-k)
  rw [Nat.add_sub_of_le hk,units_prefix_largest,units_prefix_largest] at hh
  rw [sum_Ico_eq_sum_range]
  omega

private theorem unit_power_largest {n : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (x : ℕ) :
    x^n ≡ unitBit 65537 x [MOD 65537] := by
  let : Fact (Nat.Prime 65537) := ⟨prime65537⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  by_cases hx : 65537 ∣ x
  · rw [unitBit,if_pos hx,Nat.cast_pow,(ZMod.natCast_eq_zero_iff x 65537).mpr hx]
    simp [zero_pow hn.ne']
  · have hz : (x:ZMod 65537) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff x 65537).mp h)
    obtain ⟨q,hq⟩ := hd
    rw [unitBit, if_neg hx, Nat.cast_pow, hq,pow_mul]
    have h := ZMod.pow_card_sub_one_eq_one hz
    exact (by simpa using congrArg (fun z : ZMod 65537 => z^q) h)

private theorem largest_count {n k N : ℕ} (hn : 0 < n) (hd : 65536 ∣ n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (∑ i ∈ Ico k N, unitBit 65537 i) ≡ unitBit 65537 N [MOD 65537] := by
  have hsum : (∑ i ∈ Ico k N, i^n) ≡ ∑ i ∈ Ico k N, unitBit 65537 i [MOD 65537] :=
    Nat.ModEq.sum (fun i _ => unit_power_largest hn hd i)
  rw [hs] at hsum
  exact hsum.symm.trans (unit_power_largest hn hd N)

private theorem length_test_largest {n k N : ℕ} (hn : 0 < n) (hk : k ≤ N)
    (hd : 65536 ∣ n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    let l := (N-k)%4295098369
    (l-l/65537)%65537 ≤ 2 := by
  let C := ∑ i ∈ Ico k N, unitBit 65537 i
  let L := N-k
  let l := L%4295098369
  have hc : C = L-((N+65536)/65537-(k+65536)/65537) := units_largest_interval hk
  have hb : unitBit 65537 N ≤ 1 := by unfold unitBit; split <;> omega
  have hmod := largest_count hn hd hs
  change C%65537 = (unitBit 65537 N)%65537 at hmod
  have hcases : L-L/65537 = C ∨ L-L/65537 = C+1 := by dsimp [L] at hc ⊢; omega
  have hle : (L-L/65537)%65537 ≤ 2 := by omega
  have he : L-L/65537 = l-l/65537+4295032832*(L/4295098369) := by dsimp [l]; omega
  change (l-l/65537)%65537 ≤ 2
  omega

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

private def excess (p x : ℕ) : ℕ := x-x/p

private theorem excess_shift {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    excess p (x+p*y) = excess p x+(p-1)*y := by
  unfold excess
  have hd : (x+p*y)/p = x/p+y := by
    rw [Nat.add_div_of_dvd_left (dvd_mul_right p y),Nat.mul_div_cancel_left _ hp]
  rw [hd]
  have hx := Nat.div_le_self x p
  have he : (p-1)*y+y = p*y := by
    have hh : p-1+1 = p := by omega
    simpa [add_mul] using congrArg (·*y) hh
  omega

private theorem excess_period {p x z : ℕ} (hp : 0 < p) (h : x ≡ z [MOD p*p]) :
    excess p x ≡ excess p z [MOD p] := by
  have h₁ (u : ℕ) : excess p u ≡ excess p (u%(p*p)) [MOD p] := by
    let j := u/(p*p)
    have hu : u%(p*p)+p*(p*j) = u := by
      dsimp [j]
      rw [← mul_assoc]
      exact Nat.mod_add_div u (p*p)
    nth_rw 1 [← hu]
    rw [excess_shift hp]
    exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr
      ⟨(p-1)*j,by ring⟩) |>.trans (by rw [add_zero])
  have he : x%(p*p)=z%(p*p) := h
  exact (h₁ x).trans (he ▸ (h₁ z).symm)

private theorem excess_carry {p x y z : ℕ} (hp : 0 < p)
    (h : x+p*y ≡ z [MOD p*p]) : excess p x ≡ excess p z+y [MOD p] := by
  have hh := (excess_period hp h).add_right y
  rw [excess_shift hp,add_assoc] at hh
  have he : (p-1)*y+y = p*y := by
    have hh : p-1+1 = p := by omega
    simpa [add_mul] using congrArg (·*y) hh
  rw [he] at hh
  have hzero : excess p x+p*y ≡ excess p x [MOD p] := by
    simpa only [add_zero] using (Nat.ModEq.refl (excess p x)).add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p y))
  exact hzero.symm.trans hh

private theorem two_pow_group (p c a b d : ℕ)
    (hbase : (2:ℕ)^32+c*p ≡ 1 [MOD p*p]) :
    8*2^(a+32*b)+d+p*(c*(8*2^a)*b) ≡ 8*2^a+d [MOD p*p] := by
  let R := ZMod (p*p)
  let y : R := -((c:ℕ):R)*((p:ℕ):R)
  have hpp : ((p:ℕ):R)^2 = 0 := by
    rw [pow_two, ← Nat.cast_mul]
    exact ZMod.natCast_self (p*p)
  have hy : y^2 = 0 := by rw [show y^2 = ((c:ℕ):R)^2*((p:ℕ):R)^2 by dsimp [y]; ring,hpp,mul_zero]
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbase
  push_cast at hh
  have he : (2:R)^32 = 1+y := by dsimp [y]; linear_combination hh
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [pow_add,pow_mul,he,pow_shift_sqzero 1 y hy]
  dsimp [y]
  ring

private def score (p c v d : ℕ) : ℕ :=
  (excess p (8*2^(v%32)+d) + c*(8*2^(v%32))*(v/32))%p

private theorem score_eq (p c v d : ℕ) (hp : 0 < p)
    (hbase : (2:ℕ)^32+c*p ≡ 1 [MOD p*p]) :
    excess p (8*2^v+d)%p = score p c v d := by
  have hh := two_pow_group p c (v%32) (v/32) d hbase
  rw [Nat.mod_add_div] at hh
  exact excess_carry hp hh

private def triplePass (v d : ℕ) : Prop :=
  score 17 8 v d ≤ 2 ∧ score 257 4 v d ≤ 2 ∧ score 65537 2 v d ≤ 2

private def product : ℕ := 286331153
private def period : ℕ := 9162596896

private theorem score_period (p c v d : ℕ) (hp : p ∣ product) :
    score p c (v%period) d = score p c v d := by
  have hphase : (v%period)%32 = v%32 := by unfold period; omega
  have hquot : (v%period)/32 = v/32%product := by unfold product period; omega
  unfold score
  rw [hphase,hquot]
  have hh : v/32%product ≡ v/32 [MOD p] := (Nat.mod_modEq _ _).of_dvd hp
  exact (hh.mul_left _).add_left _

private theorem coefficient_cancel {p c a b₁ b₂ d : ℕ} (hp : p.Prime)
    (h2 : ¬ p ∣ 2) (hc : ¬ p ∣ c)
    (h : (excess p (8*2^a+d)+c*(8*2^a)*b₁)%p =
        (excess p (8*2^a+d)+c*(8*2^a)*b₂)%p) : b₁ ≡ b₂ [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod p
  have h2Z : (2:R) ≠ 0 := by exact fun hz => h2 ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
  have hcZ : (c:R) ≠ 0 := fun hz => hc ((ZMod.natCast_eq_zero_iff c p).mp hz)
  have h8 : (8:R) ≠ 0 := by
    have hh := pow_ne_zero 3 h2Z
    simpa only [show (8:R) = 2^3 by norm_num] using hh
  have hd := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show
    excess p (8*2^a+d)+c*(8*2^a)*b₁ ≡ excess p (8*2^a+d)+c*(8*2^a)*b₂ [MOD p] from h)
  push_cast at hd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact mul_left_cancel₀ (mul_ne_zero hcZ (mul_ne_zero h8 (pow_ne_zero _ h2Z)))
    (add_left_cancel hd)

private theorem joint_cancel {b₁ b₂ : ℕ}
    (h₁ : b₁ ≡ b₂ [MOD 17]) (h₂ : b₁ ≡ b₂ [MOD 257]) (h₃ : b₁ ≡ b₂ [MOD 65537]) :
    b₁ ≡ b₂ [MOD product] := by
  have hh := Nat.mod_lcm (Nat.mod_lcm h₁ h₂) h₃
  have hcalc : Nat.lcm (Nat.lcm 17 257) 65537 = product := by decide
  rwa [hcalc] at hh

private noncomputable def survivors : Finset ℕ := by
  classical
  exact (range period).filter (fun v => triplePass v 2 ∨ triplePass v 3)

private noncomputable def chosenDelta (v : ℕ) : ℕ := by
  classical
  exact if triplePass v 2 then 2 else 3

private theorem chosenDelta_ok {v : ℕ} (h : v ∈ survivors) :
    (chosenDelta v = 2 ∨ chosenDelta v = 3) ∧ triplePass v (chosenDelta v) := by
  classical
  have hh := (mem_filter.mp h).2
  unfold chosenDelta
  split_ifs with h₂
  · exact ⟨Or.inl rfl,h₂⟩
  · exact ⟨Or.inr rfl,hh.resolve_left h₂⟩

private def box : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  range 32 ×ˢ (range 2 ×ˢ (range 3 ×ˢ (range 3 ×ˢ range 3)))

private noncomputable def encode (v : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (v%32,chosenDelta v-2,score 17 8 v (chosenDelta v),
    score 257 4 v (chosenDelta v),score 65537 2 v (chosenDelta v))

/-- The survivor count is a Chinese remainder bound, not an enumeration
of the 9,162,596,896 residue classes. -/
theorem surviving_class_count : survivors.card ≤ 1728 := by
  classical
  have hbox : box.card = 1728 := by simp [box,card_product]
  rw [← hbox]
  apply Finset.card_le_card_of_injOn encode
  · intro v hv
    have ⟨hd,h₁,h₂,h₃⟩ := chosenDelta_ok hv
    change encode v ∈ box
    simp only [box,encode,mem_product,mem_range]
    exact ⟨Nat.mod_lt _ (by decide),by omega,by omega,by omega,by omega⟩
  · intro x hx y hy he
    change x ∈ survivors at hx
    change y ∈ survivors at hy
    have hxB := mem_range.mp (mem_filter.mp hx).1
    have hyB := mem_range.mp (mem_filter.mp hy).1
    have hd₁ := (chosenDelta_ok hx).1
    have hd₂ := (chosenDelta_ok hy).1
    simp only [encode,Prod.mk.injEq] at he
    obtain ⟨ha,hd,h₁,h₂,h₃⟩ := he
    have hd' : chosenDelta x = chosenDelta y := by omega
    unfold score at h₁ h₂ h₃
    rw [ha,hd'] at h₁ h₂ h₃
    have h₁' := coefficient_cancel (by decide : Nat.Prime 17) (by decide) (by decide : ¬17 ∣ 8) h₁
    have h₂' := coefficient_cancel prime257 (by decide) (by decide : ¬257 ∣ 4) h₂
    have h₃' := coefficient_cancel prime65537 (by decide) (by decide : ¬65537 ∣ 2) h₃
    have hB := (joint_cancel h₁' h₂' h₃').eq_of_lt_of_lt
      (by unfold period at hxB; unfold product; omega)
      (by unfold period at hyB; unfold product; omega)
    omega

/-- All solutions in the odd-part-seven family with v ≥ 16 have their
exponent index v in the small triple-sieve residue set. -/
theorem seven_triple_sieve {n k N v : ℕ} (hv : 16 ≤ v) (hn : n = 7*2^v)
    (hN : 3 ≤ N) (hk : k+2 ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : v%period ∈ survivors := by
  classical
  have hn0 : 0 < n := by rw [hn]; positivity
  have h₁ : 16 ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (show 16 ∣ (2:ℕ)^v from pow_dvd_pow 2 (show 4 ≤ v by omega)) 7
  have h₂ : 256 ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (show 256 ∣ (2:ℕ)^v from pow_dvd_pow 2 (show 8 ≤ v by omega)) 7
  have h₃ : 65536 ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (show 65536 ∣ (2:ℕ)^v from pow_dvd_pow 2 hv) 7
  have H₁ := length_test_seventeen hn0 (by omega) h₁ hs
  have H₂ := length_test_large hn0 (by omega) h₂ hs
  have H₃ := length_test_largest hn0 (by omega) h₃ hs
  have hh (d : ℕ) (h : N-k = 8*2^v+d) : triplePass (v%period) d := by
    unfold triplePass
    rw [score_period 17 8 v d (by decide),score_period 257 4 v d (by decide),
      score_period 65537 2 v d (by decide)]
    rw [← score_eq 17 8 v d (by decide) (by decide),
      ← score_eq 257 4 v d (by decide) (by decide),← score_eq 65537 2 v d (by decide) (by decide)]
    rw [← h]
    refine ⟨?_,?_,?_⟩
    · have hE := excess_period (p := 17) (by decide) (Nat.mod_modEq (N-k) 289).symm
      change excess 17 (N-k)%17 = excess 17 ((N-k)%289)%17 at hE
      rwa [hE]
    · have hE := excess_period (p := 257) (by decide) (Nat.mod_modEq (N-k) 66049).symm
      change excess 257 (N-k)%257 = excess 257 ((N-k)%66049)%257 at hE
      rwa [hE]
    · have hE := excess_period (p := 65537) (by decide) (Nat.mod_modEq (N-k) 4295098369).symm
      change excess 65537 (N-k)%65537 = excess 65537 ((N-k)%4295098369)%65537 at hE
      rwa [hE]
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rcases seven_lengths (by omega) hn hN hk hp hs with h|h
  · exact Or.inl (hh 2 h)
  · exact Or.inr (hh 3 h)

private def SevenTripleSieve : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    ∀ v : ℕ, 16 ≤ v → n = 7*2^v → v%period ∈ survivors

def H1 : Prop := SevenTripleSieve

theorem seven_sieve_test : H1 := by
  intro n k N _ hN hk hp hs v hv hn7
  have hh := (mem_Icc.mp hk).2
  exact seven_triple_sieve hv hn7 hN (by omega) hp hs

def H2 : Prop :=
  SevenTripleSieve →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (∀ v : ℕ, 16 ≤ v → n = 7*2^v → v%period ∈ survivors)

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

end OMA.R_OeisA230718_conjecture_R1_H1_R15
