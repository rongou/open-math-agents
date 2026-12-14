import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! No odd exponent can occur in an A230718 witness. For odd endpoints a
modulo-four test alone suffices: for odd n ≥ 3 the powers repeat as
0, 1, 0, 3, and no suffix starting before an odd endpoint has the
endpoint's residue. For even endpoints we use the odd-exponent part of
the dyadic pairing argument from the sibling reduction R1. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R7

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


private theorem forbiddenScaled (P : ℤ[X]) (hP : P.eval 1 ≡ 1 [ZMOD 2])
    (s L M n : ℕ) (hL : 0 < L) (hM : 0 < M) (hsize : M*L < 2^n) :
    ¬ (2:ℤ)^n ∣ (M:ℤ)*oddSum P s L := by
  obtain ⟨b,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hL.ne'
  obtain ⟨c,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  let B := b+c
  have he : (2^c*w : ℕ)*(2^b*v) = 2^B*(w*v) := by dsimp [B]; rw [pow_add]; ring
  have hp : (2:ℕ)^B ≤ (2^c*w)*(2^b*v) := Nat.le_of_dvd (by positivity) ⟨w*v, he⟩
  have hBn : B+1 ≤ n := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : n ≤ B)).trans hp)) hsize
  have h := (oddSum_dyadic P hP b s v).mul_left' (c := (2:ℤ)^c*w)
  have he' : ((2:ℤ)^c*w)*(2^b*v) = 2^B*(w*v) := by
    dsimp [B]; rw [pow_add]; ring
  have hdiv : (2:ℤ)^(B+1) ∣ (2^c*w)*2^(b+1) := by
    refine ⟨(w:ℤ), ?_⟩
    rw [show B+1 = c+(b+1) by dsimp [B]; omega, pow_add]
    ring
  have hm := h.of_dvd hdiv
  rw [he'] at hm
  intro hd
  push_cast at hd
  have hz : (2:ℤ)^ (B+1) ∣ (2:ℤ)^B * (w*v) := by
    exact Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr
      ((pow_dvd_pow _ hBn).trans hd)))
  rw [pow_succ] at hz
  have htwo : (2:ℤ) ∣ (w:ℤ)*(v:ℤ) :=
    Int.dvd_of_mul_dvd_mul_left (by positivity : (2:ℤ)^B ≠ 0) hz
  have htwo' : (2:ℕ) ∣ w*v := by exact_mod_cast htwo
  exact (Nat.not_even_iff_odd.mpr (hw.mul hv)) (even_iff_two_dvd.mpr htwo')

private noncomputable def pairPoly (c : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C (c^2) + 3*X
  | j+2 => 2*(C (c^2)+X)*pairPoly c (j+1) - (C (c^2)-X)^2*pairPoly c j

private theorem pairRec (x y : ℤ) (j : ℕ) :
    (x^2+y^2)*(x^(2*(j+1)+1)+y^(2*(j+1)+1)) -
        (x*y)^2*(x^(2*j+1)+y^(2*j+1)) =
      x^(2*(j+2)+1)+y^(2*(j+2)+1) := by
  rw [show 2*(j+2)+1 = (2*j+1)+4 by omega, show 2*(j+1)+1 = (2*j+1)+2 by omega]
  simp only [pow_add]
  ring

private theorem pairPoly_eval (c d : ℤ) (j : ℕ) :
    2*c*(pairPoly c j).eval (d^2) = (c+d)^(2*j+1)+(c-d)^(2*j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [pairPoly]; ring
    | 1 => norm_num [pairPoly, eval_mul, eval_add]; ring
    | j+2 =>
      simp only [pairPoly, eval_sub, eval_mul, eval_ofNat, eval_add, eval_C, eval_X, eval_pow]
      calc
        _ = 2*(c^2+d^2)*(2*c*(pairPoly c (j+1)).eval (d^2))
              -(c^2-d^2)^2*(2*c*(pairPoly c j).eval (d^2)) := by ring
        _ = _ := by
          rw [ih (j+1) (by omega), ih j (by omega),
              show 2*(c^2+d^2) = (c+d)^2+(c-d)^2 by ring,
              show c^2-d^2 = (c+d)*(c-d) by ring, pairRec]

private theorem pairPoly_odd (c : ℤ) (hc : c ≡ 0 [ZMOD 2]) (j : ℕ) :
    (pairPoly c j).eval 1 ≡ 1 [ZMOD 2] := by
  have hc' : c^2 ≡ 0 [ZMOD 2] := by simpa using hc.pow 2
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [pairPoly]
    | 1 =>
      simp only [pairPoly, eval_mul, eval_add, eval_C, eval_ofNat, eval_X, mul_one]
      exact (hc'.add (Int.ModEq.refl 3)).trans (by decide)
    | j+2 =>
      simp only [pairPoly, eval_sub, eval_mul, eval_ofNat, eval_add, eval_C, eval_X, eval_pow]
      have hA := (hc'.add (Int.ModEq.refl 1)).mul_left 2
      have hB := ((hc'.sub (Int.ModEq.refl 1)).pow 2)
      have ht := (hA.mul (ih (j+1) (by omega))).sub (hB.mul (ih j (by omega)))
      exact ht.trans (by decide)

private theorem odds_pair (i s v : ℕ) :
    odds (2*i+1) s (2*v) =
      let c : ℤ := 2*((s:ℤ)+v)
      (2*c)*oddSum (pairPoly c i) 0 v := by
  let c : ℤ := 2*((s:ℤ)+v)
  change odds (2*i+1) s (2*v) = (2*c)*oddSum (pairPoly c i) 0 v
  unfold odds oddSum
  rw [two_mul v, sum_range_add, mul_sum]
  nth_rw 1 [← sum_range_reflect]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjv := mem_range.mp hj
  have heval := pairPoly_eval c (2*(j:ℤ)+1) i
  have ha : (2*↑(s+(v-1-j))+1:ℤ) = c-(2*(j:ℤ)+1) := by
    push_cast [Nat.cast_sub (show j ≤ v-1 by omega), Nat.cast_sub (show 1 ≤ v by omega)]
    dsimp [c]
    ring
  have hb : (2*↑(s+(v+j))+1:ℤ) = c+(2*(j:ℤ)+1) := by
    dsimp [c]
    ring
  rw [ha,hb, add_comm, Nat.zero_add]
  exact heval.symm

private theorem odds_odd_count (n s l : ℕ) (hl : Odd l) :
    ¬ (2:ℤ) ∣ odds n s l := by
  have hsum : odds n s l ≡ (l:ℤ) [ZMOD 2] := by
    unfold odds
    have h : (∑ j ∈ range l, (2*(s+j:ℕ)+1 : ℤ)^n) ≡
        (∑ _j ∈ range l, (1:ℤ)) [ZMOD 2] := by
      apply Int.ModEq.sum
      intro j _
      rw [← one_pow n]
      apply Int.ModEq.pow n
      rw [Int.modEq_iff_dvd]
      exact ⟨-((s+j:ℕ):ℤ), by ring⟩
    simpa using h
  intro hd
  have he := Int.modEq_zero_iff_dvd.mp (hsum.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
  have he' : (2:ℕ) ∣ l := by exact_mod_cast he
  exact (Nat.not_even_iff_odd.mpr hl) (even_iff_two_dvd.mpr he')


private theorem square_lt_pow (n : ℕ) (hn : 7 ≤ n) : 9*n^2 < 4*2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n, ← Nat.mul_assoc]
    have h₁ : 9*(n+1)^2 ≤ 9*n^2*2 := by nlinarith
    exact h₁.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

-- At exponent five, the last two summands already exclude N ≥ 12.
private theorem endpoint_five_lt_twelve {N : ℕ}
    (hpair : (N-1)^5 + (N-2)^5 ≤ N^5) : N < 12 := by
  by_contra! hN
  have ha := Nat.pow_le_pow_left (show 11*N ≤ 12*(N-1) by omega) 5
  have hb := Nat.pow_le_pow_left (show 10*N ≤ 12*(N-2) by omega) 5
  rw [mul_pow,mul_pow] at ha hb
  have hc := Nat.add_le_add ha hb
  rw [← Nat.add_mul, ← Nat.mul_add] at hc
  have hd := hc.trans (Nat.mul_le_mul_left ((12:ℕ)^5) hpair)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right
    (by decide : (12:ℕ)^5 < 11^5+10^5) (pow_pos (by omega : 0 < N) _))) hd

private theorem large_even_endpoint {n N k : ℕ}
    (hn : 3 < n) (ho : Odd n) (hN : Even N) (hkN : k+2 ≤ N)
    (hbound : N ≤ 3*n) (hpair : (N-1)^n + (N-2)^n ≤ N^n) :
    ¬ (2:ℤ)^n ∣ powerSum n N k := by
  intro hd
  let s := k/2
  let u := N/2-k/2
  have heN : N = 2*(s+u) := by
    have := Nat.mod_add_div N 2
    have := Nat.even_iff.mp hN
    dsimp [s,u]
    omega
  have hu : 0 < u := by dsimp [u]; omega
  have hdiv : (2:ℤ)^n ∣ odds n s u := by
    apply Int.modEq_zero_iff_dvd.mp
    exact (odds_congr n N k (by omega) (by omega) hN).symm.trans
      (Int.modEq_zero_iff_dvd.mpr hd)
  have hsq : N*N < 4*2^n := by
    by_cases h7 : 7 ≤ n
    · have hsm := Nat.mul_le_mul hbound hbound
      have hh := square_lt_pow n h7
      nlinarith only [hsm,hh]
    · have hn5 : n = 5 := by have := Nat.odd_iff.mp ho; omega
      subst n
      have hN12 := endpoint_five_lt_twelve hpair
      have hNe := Nat.even_iff.mp hN
      have hN10 : N ≤ 10 := by omega
      exact (Nat.mul_le_mul hN10 hN10).trans_lt (by decide)
  rcases Nat.even_or_odd u with heu | hou
  · obtain ⟨v,hv⟩ := heu
    have hv' : u=2*v := by omega
    obtain ⟨i,hi⟩ := ho
    have heq : n=2*i+1 := by omega
    let C₀ := 2*(s+v)
    have hC : (C₀:ℤ) ≡ 0 [ZMOD 2] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact ⟨(s:ℤ)+v, by simp [C₀]⟩
    have heval : odds n s u = (2*C₀:ℤ)*oddSum (pairPoly (C₀:ℤ) i) 0 v := by
      rw [heq,hv',odds_pair]
      simp [C₀]
    rw [heval] at hdiv
    have hm : 4*((2*C₀)*v) ≤ N*N := by
      rw [heN,hv']
      dsimp [C₀]
      nlinarith only [Nat.zero_le (s*s)]
    have hsize : (2*C₀)*v < 2^n := by omega
    exact forbiddenScaled _ (pairPoly_odd _ hC _) 0 v (2*C₀) n (by omega)
      (by dsimp [C₀]; omega) hsize (by simpa using hdiv)
  · exact odds_odd_count n s u hou ((dvd_pow_self _ (by omega : n ≠ 0)).trans hdiv)

/-- No even right endpoint can pass the required dyadic test. -/
private theorem odd_endpoint {n N k : ℕ} (hn : 3 < n) (ho : Odd n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N-2))
    (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hpow : (2:ℕ)^n ∣ ∑ i ∈ Ico k N, i^n) : Odd N := by
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  by_contra! hodd
  have he : Even N := by rwa [← Nat.not_even_iff_odd, not_not] at hodd
  refine large_even_endpoint (k:=k) hn ho he (by omega) hbound hpair ?_
  have h : ((2^n : ℕ):ℤ) ∣ ((∑ i ∈ Ico k N, i^n : ℕ):ℤ) := by exact_mod_cast hpow
  push_cast at h
  exact h

private theorem two_pow_four_zero {n : ℕ} (hn : 2 ≤ n) :
    (2:ℕ)^n ≡ 0 [MOD 4] := by
  rw [Nat.modEq_zero_iff_dvd, show (4:ℕ) = 2^2 by decide]
  exact pow_dvd_pow _ hn

private theorem three_pow_four_three {n : ℕ} (ho : Odd n) :
    (3:ℕ)^n ≡ 3 [MOD 4] := by
  obtain ⟨v,hv⟩ := ho
  rw [show n = 2*v+1 by omega, pow_succ, pow_mul]
  simpa using (((by decide : (3:ℕ)^2 ≡ 1 [MOD 4]).pow v).mul_right 3)

private theorem power_four_step {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (x : ℕ) :
    (x/2)%2 + x^n ≡ ((x+1)/2)%2 [MOD 4] := by
  have hx : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  by_cases h0 : x%4 = 0
  · have h := hx.pow n
    rw [h0,zero_pow (by omega : n ≠ 0)] at h
    simpa [show (x/2)%2 = 0 by omega, show ((x+1)/2)%2 = 0 by omega] using h
  by_cases h1 : x%4 = 1
  · have h := hx.pow n
    rw [h1,one_pow] at h
    simpa [show (x/2)%2 = 0 by omega, show ((x+1)/2)%2 = 1 by omega] using h
  by_cases h2 : x%4 = 2
  · have h := hx.pow n
    rw [h2] at h
    have hh := (Nat.ModEq.refl 1).add (h.trans (two_pow_four_zero hn))
    simpa [show (x/2)%2 = 1 by omega, show ((x+1)/2)%2 = 1 by omega] using hh
  · have h3 : x%4 = 3 := by omega
    have h := hx.pow n
    rw [h3] at h
    have hh := (Nat.ModEq.refl 1).add (h.trans (three_pow_four_three ho))
    have hz : (1:ℕ)+3 ≡ 0 [MOD 4] := by decide
    simpa [show (x/2)%2 = 1 by omega, show ((x+1)/2)%2 = 0 by omega] using hh.trans hz

private theorem prefix_mod_four {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (x : ℕ) :
    (∑ i ∈ range x, i^n) ≡ (x/2)%2 [MOD 4] := by
  induction x with
  | zero =>
    simp only [sum_range_zero]
    exact Nat.ModEq.refl 0
  | succ x ih =>
    rw [sum_range_succ]
    exact (ih.add (Nat.ModEq.refl (x^n))).trans (power_four_step hn ho x)

/-- Modulo four alone rules out any odd exponent ≥ 3 at an odd endpoint. -/
theorem odd_endpoint_odd_exponent {n k N : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hN : Odd N) (hk : k ≤ N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : False := by
  have hp := sum_range_add (fun x : ℕ => x^n) k (N-k)
  rw [Nat.add_sub_of_le hk] at hp
  have hi := sum_Ico_eq_sum_range (fun x : ℕ => x^n) k N
  rw [← hi,hs] at hp
  have hc := prefix_mod_four hn ho N
  rw [hp] at hc
  have ht := ((prefix_mod_four hn ho k).symm.add (Nat.ModEq.refl (N^n))).trans hc
  have hr : N ≡ N%4 [MOD 4] := by simp [Nat.ModEq]
  have hnodd := Nat.odd_iff.mp hN
  have hkb : (k/2)%2 = 0 ∨ (k/2)%2 = 1 := Nat.mod_two_eq_zero_or_one _
  by_cases h1 : N%4 = 1
  · have hh := hr.pow n
    rw [h1,one_pow] at hh
    have hz : (N/2)%2 = 0 := by omega
    have hc' := ((Nat.ModEq.refl ((k/2)%2)).add hh).symm.trans ht
    rcases hkb with hk0|hk1
    · rw [hk0,hz] at hc'
      exact (by decide : ¬ (0:ℕ)+1 ≡ 0 [MOD 4]) hc'
    · rw [hk1,hz] at hc'
      exact (by decide : ¬ (1:ℕ)+1 ≡ 0 [MOD 4]) hc'
  · have h3 : N%4 = 3 := by omega
    have hh := hr.pow n
    rw [h3] at hh
    have hz : (N/2)%2 = 1 := by omega
    have hc' := ((Nat.ModEq.refl ((k/2)%2)).add (hh.trans (three_pow_four_three ho))).symm.trans ht
    rcases hkb with hk0|hk1
    · rw [hk0,hz] at hc'
      exact (by decide : ¬ (0:ℕ)+3 ≡ 1 [MOD 4]) hc'
    · rw [hk1,hz] at hc'
      exact (by decide : ¬ (1:ℕ)+3 ≡ 1 [MOD 4]) hc'

/-- The suffix equation has no solutions with odd exponent. -/
theorem even_exponent_of_eq {n k N : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2)) (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : Even n := by
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · exfalso
    rcases Nat.even_or_odd N with he | hodd
    · have hdiv : (2:ℕ)^n ∣ N^n := pow_dvd_pow_of_dvd he.two_dvd n
      exact (Nat.not_odd_iff_even.mpr he) (odd_endpoint hn ho hN hk hpair (hs.symm ▸ hdiv))
    · exact odd_endpoint_odd_exponent (by omega) ho hodd (by have := (mem_Icc.mp hk).2; omega) hs

/-- The catalogued sequence is zero at every odd index beyond the cubic case. -/
theorem a_eq_zero_of_odd {n : ℕ} (hn : 3 < n) (ho : Odd n) :
    OeisA230718.a n = 0 := by
  have hz : {N : ℕ | N ≥ 3 ∧ ∃ k ∈ Icc 1 (N-2), ∑ i ∈ Ico k N, i^n = N^n} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro N ⟨hN,k,hk,hs⟩
    have hsub : ({N-1,N-2} : Finset ℕ) ⊆ Ico k N := by
      have hb := (mem_Icc.mp hk).2
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hp := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i^n) hsub
      (fun i _ _ => Nat.zero_le _)
    rw [sum_insert (by simp only [mem_singleton]; omega),sum_singleton,hs] at hp
    exact (Nat.not_even_iff_odd.mpr ho) (even_exponent_of_eq hn hN hk hp hs)
  rw [OeisA230718.a, if_neg (by omega : n ≠ 0)]
  dsimp only
  rw [hz]
  simp

-- Parent reduction and endpoint bound: @ArtemCherbaev.
private def EvenExponentObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n + (N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n → Even n

def H1 : Prop := EvenExponentObstruction

theorem even_exponent_test : H1 := fun _ _ _ => even_exponent_of_eq

/-- After excluding all odd exponents, only even exponents remain to search. -/
def H2 : Prop :=
  EvenExponentObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧ Even n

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
  refine ⟨main even_exponent_test, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R7
