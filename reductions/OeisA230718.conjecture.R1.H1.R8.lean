import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Exact dyadic length test for even exponents at odd endpoints. Remove the
largest odd summand, at N-2. The residual odd block has the valuation of its
length, while LTE computes the valuation of N^n-(N-2)^n. Even bases vanish
modulo 2^n, which gives the exact equivalence below at every smaller power.
The odd-square block argument is adapted from the sibling reduction R1. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R8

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

private theorem residual_modEq {n k N : ℕ} (hn : 0 < n) (hN : Odd N)
    (hk : k+2 ≤ N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    odds n (k/2) (N/2-k/2-1) ≡ (N:ℤ)^n - ((N-2:ℕ):ℤ)^n [ZMOD 2^n] := by
  have hN3 : 3 ≤ N := by have := Nat.odd_iff.mp hN; omega
  have he : Even (N-1) := by
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp hN
    omega
  have hlast : powerSum n N k = powerSum n (N-1) k + ((N-1:ℕ):ℤ)^n := by
    unfold powerSum
    nth_rw 1 [show N = (N-1)+1 by omega]
    exact sum_Ico_succ_top (by omega : k ≤ N-1) (fun x : ℕ => (x:ℤ)^n)
  have heven : ((N-1:ℕ):ℤ)^n ≡ 0 [ZMOD 2^n] := by
    rw [Int.modEq_zero_iff_dvd]
    have hh : (2:ℤ) ∣ ((N-1:ℕ):ℤ) := by exact_mod_cast he.two_dvd
    exact pow_dvd_pow_of_dvd hh n
  have hsZ : powerSum n N k = (N:ℤ)^n := by
    unfold powerSum
    exact_mod_cast hs
  have hsum : powerSum n N k ≡ powerSum n (N-1) k [ZMOD 2^n] := by
    rw [hlast]
    simpa using (Int.ModEq.refl (powerSum n (N-1) k)).add heven
  have hh := (hsZ ▸ hsum).trans (odds_congr n (N-1) k hn (by omega) he)
  have hlen : (N-1)/2-k/2 = (N/2-k/2-1)+1 := by
    have := Nat.odd_iff.mp hN
    omega
  rw [hlen] at hh
  unfold odds at hh
  rw [sum_range_succ] at hh
  have hl : 2*(k/2+(N/2-k/2-1))+1 = N-2 := by
    have := Nat.odd_iff.mp hN
    omega
  have hz : (2*(k/2+(N/2-k/2-1):ℕ)+1 : ℤ) = ((N-2:ℕ):ℤ) := by exact_mod_cast hl
  rw [hz] at hh
  simpa only [add_sub_cancel_right, odds] using
    (hh.sub (Int.ModEq.refl (((N-2:ℕ):ℤ)^n))).symm

private theorem endpoint_gap_val {n N : ℕ} (hn : 0 < n) (he : Even n)
    (hN : Odd N) (h3 : 3 ≤ N) :
    padicValNat 2 (N^n-(N-2)^n) = padicValNat 2 n + padicValNat 2 (N-1) + 1 := by
  have hdiff : N-(N-2) = 2 := by omega
  have hsum : N+(N-2) = 2*(N-1) := by omega
  have hno : ¬2 ∣ N := fun h => (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr h)
  have hc := padicValNat.pow_two_sub_pow (y := N-2) (by omega : N-2 < N)
    (by rw [hdiff]) hno hn.ne' he
  rw [hdiff, hsum, padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by omega : N-1 ≠ 0),
    padicValNat_self] at hc
  omega

/-- At odd endpoints the precise amount of dyadic divisibility of the number
of odd summands other than the largest one is determined by the exponent
and the distance from the endpoint to 1, up to the precision 2^n. -/
theorem dyadic_length_iff {n k N : ℕ} (hn : 0 < n) (he : Even n)
    (hN : Odd N) (hk : k+2 ≤ N) (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (d : ℕ) (hd : d ≤ n) :
    (2:ℕ)^d ∣ N/2-k/2-1 ↔ d ≤ padicValNat 2 n + padicValNat 2 (N-1) + 1 := by
  let L := N/2-k/2-1
  obtain ⟨i,hi⟩ := he
  have heven : Even n := ⟨i,hi⟩
  have hne : n = 2*i := by omega
  let P : ℤ[X] := X^i
  have hP : P.eval 1 ≡ 1 [ZMOD 2] := by simp [P]
  have hval : odds n (k/2) L = oddSum P (k/2) L := by
    unfold odds oddSum
    apply sum_congr rfl
    intro j _
    rw [hne,pow_mul]
    simp [P,eval_pow]
  have hN3 : 3 ≤ N := by have := Nat.odd_iff.mp hN; omega
  have hlt : (N-2)^n < N^n := Nat.pow_lt_pow_left (by omega) hn.ne'
  have hc := (residual_modEq hn hN hk hs).of_dvd (pow_dvd_pow (2:ℤ) hd)
  change odds n (k/2) L ≡ (N:ℤ)^n - ((N-2:ℕ):ℤ)^n [ZMOD 2^d] at hc
  rw [hval] at hc
  have hz : (N:ℤ)^n - ((N-2:ℕ):ℤ)^n = ((N^n-(N-2)^n:ℕ):ℤ) := by
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  rw [hz] at hc
  rw [← odd_block_dvd_iff P hP (k/2) L d, ← endpoint_gap_val hn heven hN hN3,
    ← padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)]
  constructor
  · intro h
    have h' := Int.modEq_zero_iff_dvd.mp (hc.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
    exact_mod_cast h'
  · intro h
    have h' : (2:ℤ)^d ∣ ((N^n-(N-2)^n:ℕ):ℤ) := by exact_mod_cast h
    exact Int.modEq_zero_iff_dvd.mp (hc.trans (Int.modEq_zero_iff_dvd.mpr h'))

private theorem six_square_lt_pow (n : ℕ) (hn : 10 ≤ n) : 6*n^2 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    have hh : 6*(n+1)^2 ≤ (6*n^2)*2 := by nlinarith
    exact hh.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

/-- Once n ≥ 10 the endpoint bound makes the dyadic precision sufficient
to recover the valuation exactly. In particular the residual count is nonzero. -/
theorem dyadic_length_exact {n k N : ℕ} (hn : 10 ≤ n) (he : Even n)
    (hN : Odd N) (hk : k+2 ≤ N) (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    0 < N/2-k/2-1 ∧ padicValNat 2 (N/2-k/2-1) =
      padicValNat 2 n + padicValNat 2 (N-1) + 1 := by
  let V := padicValNat 2 n + padicValNat 2 (N-1) + 1
  let L := N/2-k/2-1
  have hNb := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have hn0 : n ≠ 0 := by omega
  have hN1 : N-1 ≠ 0 := by have := Nat.odd_iff.mp hN; omega
  have hnv : 2^(padicValNat 2 n) ≤ n := Nat.le_of_dvd (by omega)
    ((padicValNat_dvd_iff_le hn0).mpr le_rfl)
  have hNv : 2^(padicValNat 2 (N-1)) ≤ N-1 := Nat.le_of_dvd (by omega)
    ((padicValNat_dvd_iff_le hN1).mpr le_rfl)
  have hvb : (2:ℕ)^V < 2^n := by
    calc
      _ = 2^(padicValNat 2 n)*2^(padicValNat 2 (N-1))*2 := by dsimp [V]; rw [pow_succ,pow_add]
      _ ≤ n*(N-1)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnv hNv)
      _ ≤ 6*n^2 := by
        have h := Nat.mul_le_mul_left n (show N-1 ≤ 3*n by omega)
        nlinarith only [h]
      _ < _ := six_square_lt_pow n hn
  have hvn : V < n := by
    by_contra! h
    exact (not_le_of_gt hvb) (Nat.pow_le_pow_right (by decide) h)
  have hl := (dyadic_length_iff (by omega) he hN hk hs V hvn.le).mpr le_rfl
  have hh : ¬ (2:ℕ)^(V+1) ∣ L := by
    intro h
    have ht := (dyadic_length_iff (by omega) he hN hk hs (V+1) (by omega)).mp h
    change V+1 ≤ V at ht
    omega
  have hL : 0 < L := by
    by_contra! h
    have heq : L = 0 := by omega
    exact hh (heq ▸ dvd_zero _)
  have hv₁ := (padicValNat_dvd_iff_le hL.ne').mp hl
  have hv₂ : ¬ V+1 ≤ padicValNat 2 L := fun ht =>
    hh ((padicValNat_dvd_iff_le hL.ne').mpr ht)
  change 0 < L ∧ padicValNat 2 L = V
  exact ⟨hL, by omega⟩

/-- The extra endpoint-dependent modulus implies a lower bound for N. -/
theorem dyadic_endpoint_lower_bound {n k N : ℕ} (hn : 10 ≤ n) (he : Even n)
    (hN : Odd N) (hk : k+2 ≤ N) (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (2:ℕ)^(padicValNat 2 n + padicValNat 2 (N-1) + 2) < N := by
  obtain ⟨hl,hv⟩ := dyadic_length_exact hn he hN hk hpair hs
  have hd := (padicValNat_dvd_iff_le hl.ne').mpr (le_of_eq hv.symm)
  have hL := Nat.le_of_dvd hl hd
  rw [show padicValNat 2 n + padicValNat 2 (N-1) + 2 =
    (padicValNat 2 n + padicValNat 2 (N-1) + 1)+1 by omega, pow_succ]
  omega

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

/-- The odd part seven admits only two candidate lengths at odd endpoints,
and the endpoint must be three modulo four. -/
theorem odd_part_seven_endpoint {n k N : ℕ} (hn : 10 ≤ n) (he : Even n)
    (hN : Odd N) (hk : k+2 ≤ N) (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (h7 : n = 7*2^(padicValNat 2 n)) :
    N%4 = 3 ∧ N < 2*n ∧
      (N-k = 8*2^(padicValNat 2 n)+2 ∨ N-k = 8*2^(padicValNat 2 n)+3) := by
  let t := (2:ℕ)^(padicValNat 2 n)
  change n = 7*t at h7
  have ht : 0 < t := by dsimp [t]; positivity
  have hodd := Nat.odd_iff.mp hN
  have ⟨hpos,hval⟩ := dyadic_length_exact hn he hN hk hpair hs
  have hv : 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp
    (by simpa using he.two_dvd)
  have hd : 14 ∣ n := by
    conv_rhs => rw [h7]
    change 7*2^1 ∣ 7*2^(padicValNat 2 n)
    exact Nat.mul_dvd_mul_left 7 (pow_dvd_pow 2 hv)
  have hupper := three_term_endpoint_bound (by omega) hd (by omega)
    (three_terms_fit (by omega : k+3 ≤ N) hs)
  have hmod : N%4 = 3 := by
    by_contra! hne
    have hm : N%4 = 1 := by omega
    have h4 : 2^2 ∣ N-1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hw : 2 ≤ padicValNat 2 (N-1) :=
      (padicValNat_dvd_iff_le (by omega : N-1 ≠ 0)).mp h4
    have hlow := dyadic_endpoint_lower_bound hn he hN hk hpair hs
    have hlow' : (2:ℕ)^(padicValNat 2 n+4) < N :=
      (Nat.pow_le_pow_right (by decide) (by omega : padicValNat 2 n+4 ≤
        padicValNat 2 n+padicValNat 2 (N-1)+2)).trans_lt hlow
    rw [pow_add] at hlow'
    change t*16 < N at hlow'
    omega
  have hw : padicValNat 2 (N-1) = 1 := by
    have hh (d : ℕ) := padicValNat_dvd_iff_le (p := 2) (n := d) (by omega : N-1 ≠ 0)
    have h₁ : (2:ℕ)^1 ∣ N-1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h₂ : ¬ (2:ℕ)^2 ∣ N-1 := fun hh₄ => by
      have hh₄' := Nat.mod_eq_zero_of_dvd hh₄
      omega
    have hb₁ := (hh 1).mp h₁
    have hb₂ : ¬ 2 ≤ padicValNat 2 (N-1) := fun hle => h₂ ((hh 2).mpr hle)
    omega
  rw [hw, show padicValNat 2 n+1+1 = padicValNat 2 n+2 by omega] at hval
  have hdiv := (padicValNat_dvd_iff_le hpos.ne').mpr hval.ge
  rw [pow_add] at hdiv
  change t*4 ∣ N/2-k/2-1 at hdiv
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq; omega
    have hb := Nat.mul_le_mul_left (t*4) (show 2 ≤ q by omega)
    rw [← hq] at hb
    omega
  rw [hq1,mul_one] at hq
  exact ⟨hmod,hupper,by omega⟩

private def EndpointConditions (n k N : ℕ) : Prop :=
  (0 < N/2-k/2-1 ∧ padicValNat 2 (N/2-k/2-1) =
    padicValNat 2 n + padicValNat 2 (N-1) + 1) ∧
  (n = 7*2^(padicValNat 2 n) → N%4 = 3 ∧ N < 2*n ∧
    (N-k = 8*2^(padicValNat 2 n)+2 ∨ N-k = 8*2^(padicValNat 2 n)+3))

private def ExactLengthTest : Prop :=
  ∀ n k N : ℕ, 10 ≤ n → Even n → Odd N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    EndpointConditions n k N

def H1 : Prop := ExactLengthTest

theorem exact_length_test : H1 := by
  intro n k N hn he hN hk hp hs
  have hh := (mem_Icc.mp hk).2
  have hodd := Nat.odd_iff.mp hN
  have hk2 : k+2 ≤ N := by have := (mem_Icc.mp hk).1; omega
  exact ⟨dyadic_length_exact hn he hN hk2 hp hs, odd_part_seven_endpoint hn he hN hk2 hp hs⟩

def H2 : Prop :=
  ExactLengthTest →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (10 ≤ n → Even n → Odd N → EndpointConditions n k N)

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
  refine ⟨main exact_length_test, ?_⟩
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
  exact ⟨n,N,k,hn,hN,hk,hpair,he,fun hn10 hev hodd => htest n k N hn10 hev hodd hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R8
