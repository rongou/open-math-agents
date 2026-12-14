import OMAReductions.R_OeisA230718_conjecture_R1_H1_R5
import Mathlib

/-! Restrictions on the suffix search from parity, endpoint bounds and prime-square residues. -/

-- The odd-endpoint and short-suffix arguments are adapted from the landed
-- reductions R1.H1.R1 and R1.H1.R4. The dyadic congruence comes from R1.H1.R5.
open Finset

namespace OMA.R_OeisA230718_conjecture_R1_H1_R5_H2_R1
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


private theorem square_lt_pow (n : ℕ) (hn : 10 ≤ n) : 9*n^2 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have h₁ : 9*(n+1)^2 ≤ 9*n^2*2 := by nlinarith
    exact h₁.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

private theorem large_even_endpoint {n N k : ℕ}
    (hn : 10 ≤ n) (hN : Even N) (hkN : k+2 ≤ N) (hbound : N ≤ 3*n) :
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
  have hsq : N*N < 2^n := by
    have hsm := Nat.mul_le_mul hbound hbound
    have hh := square_lt_pow n hn
    nlinarith only [hsm,hh]
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨i,hi⟩ := he
    have heq : n=2*i := by omega
    let P : ℤ[X] := X^i
    have hP : P.eval 1 ≡ 1 [ZMOD 2] := by simp [P]
    have hO : odds n s u = oddSum P s u := by
      unfold odds oddSum
      apply sum_congr rfl
      intro j _
      rw [heq,pow_mul]
      simp [P,eval_pow]
    have huN : u ≤ N := by omega
    have hNN := Nat.le_mul_of_pos_right N (by omega : 0 < N)
    have hsize : 1*u < 2^n := by simp only [one_mul]; exact huN.trans_lt (hNN.trans_lt hsq)
    rw [hO, ← one_mul (oddSum P s u)] at hdiv
    exact forbiddenScaled P hP s u 1 n hu (by decide) hsize hdiv
  · rcases Nat.even_or_odd u with heu | hou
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
      have hm : (2*C₀)*v ≤ N*N := by
        calc
          (2*C₀)*v = C₀*(2*v) := by ring
          _ ≤ N*N := Nat.mul_le_mul (by dsimp [C₀]; omega) (by omega)
      exact forbiddenScaled _ (pairPoly_odd _ hC _) 0 v (2*C₀) n (by omega)
        (by dsimp [C₀]; omega) (hm.trans_lt hsq) (by simpa using hdiv)
    · exact odds_odd_count n s u hou ((dvd_pow_self _ (by omega : n ≠ 0)).trans hdiv)

private theorem small_even_endpoint :
    ∀ (n : Fin 10) (N k : Fin 30),
      3 < n.val → 3 ≤ N.val → 1 ≤ k.val → k.val + 2 ≤ N.val →
      N.val ≤ 3*n.val → N.val % 2 = 0 →
      (N.val-1)^n.val + (N.val-2)^n.val ≤ N.val^n.val →
      ¬ (2:ℕ)^n.val ∣ ∑ i ∈ Ico k.val N.val, i^n.val := by
  decide +kernel

/-- No even right endpoint can pass the required dyadic test. -/
theorem odd_endpoint {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N-2))
    (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hpow : (2:ℕ)^n ∣ ∑ i ∈ Ico k N, i^n) : Odd N := by
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  by_contra! hodd
  have he : Even N := by rwa [← Nat.not_even_iff_odd, not_not] at hodd
  by_cases hn' : 10 ≤ n
  · refine large_even_endpoint (k:=k) hn' he (by omega) hbound ?_
    have h : ((2^n : ℕ):ℤ) ∣ ((∑ i ∈ Ico k N, i^n : ℕ):ℤ) := by exact_mod_cast hpow
    push_cast at h
    exact h
  · have hkk : k+2 ≤ N := by omega
    exact small_even_endpoint ⟨n,by omega⟩ ⟨N,by omega⟩ ⟨k,by omega⟩ hn hN hk1
      hkk hbound (Nat.even_iff.mp he) hpair hpow

/-- The suffix equation at exponent at least four has only odd endpoints. -/
theorem odd_endpoint_of_eq {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2))
    (he : (∑ i ∈ Ico k N, i^n) = N^n) : Odd N := by
  have hb : k ≤ N-2 := (mem_Icc.mp hk).2
  have hsub : ({N-1,N-2} : Finset ℕ) ⊆ Ico k N := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega,by omega⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i^n) hsub
    (fun i _ _ => Nat.zero_le _)
  rw [sum_insert (by simp only [mem_singleton]; omega),sum_singleton,he] at ht
  rcases Nat.even_or_odd N with hv | ho
  · have hd : (2:ℕ)^n ∣ N^n := pow_dvd_pow_of_dvd hv.two_dvd n
    exact odd_endpoint hn hN hk ht (he.symm ▸ hd)
  · exact ho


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

private theorem val_ne_zero {n : ℕ} (hn : 0 < n) (he : Even n) : 1 ≤ padicValNat 2 n := by
  apply (padicValNat_dvd_iff_le hn.ne').mp
  simpa using he.two_dvd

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
  have hc := OMA.R_OeisA230718_conjecture_R1_H1_R5.length_congruence hn he (by omega : N-2 ≤ N) hS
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


/-- The excluded lengths two and three and the dyadic congruence force
at least `2^(3 + v₂(n)) - 1` terms, or three more at an odd endpoint. -/
theorem even_length_bound {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2)) (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    2 * 2^(padicValNat 2 n+2) - 1 + 3*(N%2) ≤ N-k := by
  have ⟨hl,hh⟩ := mem_Icc.mp hk
  have h4 : 4 ≤ N-k := by
    by_contra! h
    have hu : N-k = 2 ∨ N-k = 3 := by omega
    rw [sum_Ico_eq_sum_range] at hs
    rcases hu with hu | hu
    · have hbn := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
      apply no_two_even hn he hN hbn
      rw [hu, show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one, add_zero,
        show k+1 = N-1 by omega, show k = N-2 by omega] at hs
      exact hs
    · apply no_three (by omega : 0 < n) he (k := k)
      rw [hu, show (3:ℕ) = 2+1 by decide, sum_range_succ, show (2:ℕ) = 1+1 by decide,
        sum_range_succ, sum_range_one, add_zero] at hs
      rwa [show k+3 = N by omega]
  let M := 2^(padicValNat 2 n+2)
  let c := N/2-k/2
  have hM : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3 ≤ padicValNat 2 n+2 by have := val_ne_zero (show 0 < n by omega) he; omega)
  have hc : c ≡ N%2 [MOD M] := OMA.R_OeisA230718_conjecture_R1_H1_R5.length_congruence hn he (by omega) hs
  have hmod : c%M = N%2 := by
    change c%M = (N%2)%M at hc
    rwa [Nat.mod_eq_of_lt (by omega : N%2 < M)] at hc
  have hC : 2 ≤ c := by dsimp [c]; omega
  have hcM : c ≥ M+N%2 := by
    have hq : 1 ≤ c/M := by
      by_cases hz : c/M = 0
      · have hf := Nat.mod_add_div c M
        simp only [hz,mul_zero,add_zero,hmod] at hf
        omega
      · exact Nat.pos_of_ne_zero hz
    have hf := Nat.mod_add_div c M
    have hh := Nat.mul_le_mul_left M hq
    rw [hmod] at hf
    omega
  change 2*M-1+3*(N%2) ≤ N-k
  dsimp only [c] at hcM
  omega


private theorem odd_power_mod_four (n i : ℕ) (hn : 2 ≤ n) (ho : Odd n) :
    (i : ZMod 4) ^ n = if Odd i then (i : ZMod 4) else 0 := by
  have hcast : ((i % 4 : ℕ) : ZMod 4) = i := ZMod.natCast_mod i 4
  have hodd : Odd i ↔ Odd (i % 4) := by
    simp only [Nat.odd_iff]
    omega
  simp only [← hcast, hodd]
  have hlt : i % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = r at *
  interval_cases r
  · simp [Nat.odd_iff, show n ≠ 0 by omega]
  · simp
  · change (2 : ZMod 4) ^ n = if Odd (2 : ℕ) then 2 else 0
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, pow_add, show (2 : ZMod 4) ^ 2 = 0 by decide]
    simp [Nat.odd_iff]
  · have hm : (3 : ZMod 4) = -1 := by decide
    simp [Nat.odd_iff, hm, ho.neg_one_pow]

private theorem prefix_mod_four (n N : ℕ) (hn : 2 ≤ n) (ho : Odd n) :
    (∑ i ∈ range N, (i : ZMod 4) ^ n) = ((N / 2 : ℕ) : ZMod 4) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, odd_power_mod_four n N hn ho]
    by_cases h : Odd N
    · rw [if_pos h, show (N + 1) / 2 = N / 2 + 1 by
          simp only [Nat.odd_iff] at h; omega]
      have hN : (N : ZMod 4) = 2 * ((N / 2 : ℕ) : ZMod 4) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (fun x : ℕ => (x : ZMod 4)) (show N = 2 * (N / 2) + 1 by
          simp only [Nat.odd_iff] at h; omega)
      rw [hN]
      push_cast
      ring
    · rw [if_neg h, add_zero, show (N + 1) / 2 = N / 2 by
          simp only [Nat.odd_iff] at h; omega]

private theorem odd_endpoint_contradiction (m l : ℕ) :
    ((m : ZMod 4) ^ 2 - (l : ZMod 4) ^ 2) ≠ 2 * (m : ZMod 4) + 1 := by
  have hm : ((m % 4 : ℕ) : ZMod 4) = m := ZMod.natCast_mod m 4
  have hl : ((l % 4 : ℕ) : ZMod 4) = l := ZMod.natCast_mod l 4
  rw [← hm, ← hl]
  have hm4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
  have hl4 : l % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize m % 4 = a at *
  generalize l % 4 = b at *
  interval_cases a <;> interval_cases b <;> decide

/-- All solutions above exponent three have even exponent. -/
theorem exponent_even {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : Even n := by
  by_contra hnEven
  have ho : Odd n := Nat.not_even_iff_odd.mp hnEven
  have hNodd := odd_endpoint_of_eq hn hN hk he
  have hkle : k ≤ N := by have := (mem_Icc.mp hk).2; omega
  have hcast : (∑ i ∈ Ico k N, (i : ZMod 4) ^ n) = (N : ZMod 4) ^ n := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ZMod 4)) he
  have hcon := sum_Ico_consecutive (fun i : ℕ => (i : ZMod 4) ^ n)
    (Nat.zero_le k) hkle
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, hcast, prefix_mod_four n k (by omega) ho,
    prefix_mod_four n N (by omega) ho, odd_power_mod_four n N (by omega) ho,
    if_pos hNodd] at hcon
  have hNcast : (N : ZMod 4) = 2 * ((N / 2 : ℕ) : ZMod 4) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (fun x : ℕ => (x : ZMod 4)) (show N = 2 * (N / 2) + 1 by
      simp only [Nat.odd_iff] at hNodd; omega)
  exact odd_endpoint_contradiction (N / 2) (k / 2) (by rw [← hNcast, ← hcon]; abel)




private theorem next_power_lower (i r : ℕ) :
    i ^ (r + 1) + (r + 1) * i ^ r ≤ (i + 1) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (i + 1) (r + 1)]
    calc
      _ ≤ (i ^ (r + 1) + (r + 1) * i ^ r) * (i + 1) := by
        rw [show i ^ (r + 1 + 1) = i ^ (r + 1) * i from pow_succ _ _,
          show i ^ (r + 1) = i ^ r * i from pow_succ _ _]
        nlinarith only [Nat.zero_le ((r + 1) * i ^ r)]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem double_power_le_next {n i : ℕ} (hn : 0 < n) (he : Even n)
    (hi : 5 * i ≤ 6 * n) : 2 * i ^ n ≤ (i + 1) ^ n := by
  obtain ⟨r, hr⟩ := he
  have hr0 : r ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hscale : 5 * i ≤ 12 * (m + 1) := by omega
  have hmul := Nat.mul_le_mul_right (i ^ m) hscale
  have hmain := Nat.mul_le_mul_left 12 (next_power_lower i m)
  have hlam : 17 * i ^ (m + 1) ≤ 12 * (i + 1) ^ (m + 1) := by
    have hmul' : 5 * i ^ (m + 1) ≤ 12 * ((m + 1) * i ^ m) := by
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmul
    nlinarith only [hmain, hmul']
  have hsquare := Nat.pow_le_pow_left hlam 2
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hsquare
  have hn2 : (m + 1) * 2 = n := by omega
  rw [hn2] at hsquare
  norm_num at hsquare
  omega

private theorem suffix_le_endpoint_sub {n k N : ℕ} (hkN : k ≤ N)
    (step : ∀ i ∈ Ico k N, 2 * i ^ n ≤ (i + 1) ^ n) :
    (∑ i ∈ Ico k N, i ^ n) + k ^ n ≤ N ^ n := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hk ih =>
    rw [sum_Ico_succ_top hk]
    have hi := ih fun i hi => step i (mem_Ico.mpr
      ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩)
    have hstep := step N (mem_Ico.mpr ⟨hk, Nat.lt_succ_self _⟩)
    omega

/-- Every even-exponent witness has right endpoint exceeding one plus
six fifths of the exponent. -/
theorem even_endpoint_lower {n N k : ℕ} (hn : 0 < n) (he : Even n)
    (hk : 0 < k) (hkN : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : 6 * n < 5 * (N - 1) := by
  by_contra! h
  have hsuffix := suffix_le_endpoint_sub (n := n) hkN fun i hi =>
    double_power_le_next hn he
      ((Nat.mul_le_mul_left 5 (show i ≤ N - 1 by have := (mem_Ico.mp hi).2; omega)).trans h)
  have hpos : 0 < k ^ n := pow_pos hk _
  omega

/-- The midpoint estimate for the logarithmic increment improves the
lower endpoint bound by one half. -/
theorem endpoint_log_lower_centered {n N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (n : ℝ) < ((N : ℝ) - 1 / 2) * Real.log 2 := by
  by_contra! h
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep (i : ℕ) (hi : i ∈ Ico k N) : 2 * i ^ n ≤ (i + 1) ^ n := by
    have hi0 : (0 : ℝ) < i := by
      exact_mod_cast hk.trans_le (mem_Ico.mp hi).1
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have him : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
    have hile : (i : ℝ) + 1 ≤ N := by
      exact_mod_cast Nat.succ_le_iff.mpr (mem_Ico.mp hi).2
    have hratio := Real.le_log_one_add_of_nonneg (div_nonneg zero_le_one hi0.le)
    have harg : 1 + 1 / (i : ℝ) = ((i : ℝ) + 1) / i := by field_simp
    rw [harg, Real.log_div hi1.ne' hi0.ne'] at hratio
    have hval : 2 * (1 / (i : ℝ)) / (1 / (i : ℝ) + 2) = 1 / ((i : ℝ) + 1 / 2) := by
      field_simp
      ring
    rw [hval] at hratio
    have hmajor : Real.log 2 ≤ (n : ℝ) / ((i : ℝ) + 1 / 2) := by
      apply (le_div_iff₀ him).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hile]) hlog2).trans h
    have hlogs : Real.log (2 * (i : ℝ) ^ n) ≤ Real.log (((i : ℝ) + 1) ^ n) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hi0.ne'), Real.log_pow, Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg n)
      rw [mul_sub, mul_one_div] at hmul
      linarith only [hmul, hmajor]
    have hpow := (Real.log_le_log_iff (by positivity) (pow_pos hi1 _)).mp hlogs
    exact_mod_cast hpow
  have hbound := suffix_le_endpoint_sub hkN hstep
  have hpos : 0 < k ^ n := pow_pos hk _
  omega

/-- A witness requires the endpoint times the natural logarithm of two
to exceed the exponent. -/
theorem endpoint_log_lower {n N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : (n : ℝ) < N * Real.log 2 :=
  (endpoint_log_lower_centered hk hkN hs).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (Real.log_nonneg (by norm_num)))

/-- The last t summands bound a geometric sum whose ratio is determined
by the exponent and the endpoint minus t. -/
theorem geometric_suffix_bound {n N k t : ℕ} (htN : t < N) (hkt : k ≤ N - t)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (∑ j ∈ Icc 1 t, Real.exp (-(n : ℝ) / ((N : ℝ) - t)) ^ j) ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht0 : (0 : ℝ) < (N : ℝ) - t := sub_pos.mpr (by exact_mod_cast htN)
  have hpoint (j : ℕ) (hj : j ≤ t) :
      Real.exp (-(n : ℝ) / ((N : ℝ) - t)) ^ j ≤
        (((N - j : ℕ) : ℝ) / N) ^ n := by
    have hjN : j < N := hj.trans_lt htN
    have hj0 : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjN)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hN0 hj0)
    rw [Real.log_div hN0.ne' hj0.ne'] at hlog
    have hlogs : -(j : ℝ) / ((N : ℝ) - j) ≤
        Real.log (((N : ℝ) - j) / N) := by
      rw [Real.log_div hj0.ne' hN0.ne']
      have hident : (N : ℝ) / ((N : ℝ) - j) - 1 = (j : ℝ) / ((N : ℝ) - j) := by
        field_simp
        ring
      rw [hident] at hlog
      rw [neg_div]
      linarith only [hlog]
    have hdenom : (N : ℝ) - t ≤ (N : ℝ) - j := by
      exact sub_le_sub_left (by exact_mod_cast hj) _
    have hratio : (j : ℝ) / ((N : ℝ) - j) ≤ (j : ℝ) / ((N : ℝ) - t) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht0 hdenom
    have hlogm := mul_le_mul_of_nonneg_left
      ((neg_le_neg hratio).trans (by simpa only [neg_div] using hlogs)) (Nat.cast_nonneg n)
    rw [Nat.cast_sub hjN.le, ← Real.exp_nat_mul, ← Real.exp_log (div_pos hj0 hN0),
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [show (j : ℝ) * (-(n : ℝ) / ((N : ℝ) - t)) =
      (n : ℝ) * -((j : ℝ) / ((N : ℝ) - t)) by ring]
    exact hlogm
  let e : Icc 1 t ↪ ℕ :=
    ⟨fun j => N - j.val, fun x y h => Subtype.ext (by
      have hx := (mem_Icc.mp x.property).2
      have hy := (mem_Icc.mp y.property).2
      change N - x.val = N - y.val at h
      omega)⟩
  have hsub : Finset.univ.map e ⊆ Ico k N := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hx
    obtain ⟨hj1, hjt⟩ := mem_Icc.mp j.property
    exact mem_Ico.mpr ⟨by change k ≤ N - j.val; omega, by change N - j.val < N; omega⟩
  have hsum : (∑ i ∈ Ico k N, ((i : ℝ) / N) ^ n) = 1 := by
    have hcast : (∑ i ∈ Ico k N, (i : ℝ) ^ n) = (N : ℝ) ^ n := by exact_mod_cast hs
    simp only [div_pow, ← sum_div, hcast, div_self (pow_ne_zero _ hN0.ne')]
  calc
    _ ≤ ∑ j ∈ Icc 1 t, (((N - j : ℕ) : ℝ) / N) ^ n :=
      sum_le_sum fun j hj => hpoint j (mem_Icc.mp hj).2
    _ = ∑ i ∈ Finset.univ.map e, ((i : ℝ) / N) ^ n := by
      rw [sum_map]
      exact (Finset.sum_coe_sort (Icc 1 t) (fun j : ℕ => (((N - j : ℕ) : ℝ) / N) ^ n)).symm
    _ ≤ _ := hsum ▸ (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity) :
      (∑ i ∈ Finset.univ.map e, ((i : ℝ) / N) ^ n) ≤ ∑ i ∈ Ico k N, ((i : ℝ) / N) ^ n)

private theorem endpoint_upper_of_geometric_test {n N k t : ℕ} {q r : ℝ}
    (htN : t < N) (hlen : k + t ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (-q))
    (hseries : 1 < ∑ j ∈ Icc 1 t, r ^ j) : q * ((N : ℝ) - t) < n := by
  by_contra! h
  have hN0 : (0 : ℝ) < (N : ℝ) - t := sub_pos.mpr (by exact_mod_cast htN)
  have hg := geometric_suffix_bound htN (by omega : k ≤ N - t) hs
  have hquot : (n : ℝ) / ((N : ℝ) - t) ≤ q :=
    (div_le_iff₀ hN0).mpr h
  have hr' : r ≤ Real.exp (-(n : ℝ) / ((N : ℝ) - t)) := by
    rw [neg_div]
    exact hr.trans (Real.exp_le_exp.mpr (neg_le_neg hquot))
  exact (not_lt_of_ge ((sum_le_sum (fun j (_ : j ∈ Icc 1 t) =>
    pow_le_pow_left₀ hr0 hr' j)).trans hg)) hseries

/-- A witness with at least five summands has right endpoint below
three halves of the exponent plus five. -/
theorem endpoint_upper_of_five_terms {n N k : ℕ} (hk : 0 < k)
    (hlen : k + 5 ≤ N) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    2 * N < 3 * n + 10 := by
  have hexp : Real.exp (2 / 3) < 100 / 51 := by
    have hh := Real.exp_bound' (x := (2 : ℝ) / 3) (by norm_num) (by norm_num)
      (n := 6) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    linarith
  have hr : (51 : ℝ) / 100 ≤ Real.exp (-(2 / 3)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [mul_le_mul_of_nonneg_left hexp.le (show 0 ≤ (51 : ℝ) / 100 by norm_num)]
  have hsums : 1 < ∑ j ∈ Icc 1 5, ((51 : ℝ) / 100) ^ j := by
    rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hb := endpoint_upper_of_geometric_test (t := 5) (by omega) hlen hs
    (by norm_num) hr hsums
  have hb' : (2 : ℝ) * N < 3 * n + 10 := by linarith
  exact_mod_cast hb'

/-- Fourteen summands already constrain the slope of the endpoint window
to less than 10,000 divided by 6,931. -/
theorem endpoint_upper_of_fourteen_terms {n N k : ℕ} (hk : 0 < k)
    (hlen : k + 14 ≤ N) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    6931 * N < 10000 * n + 97034 := by
  have hexp : Real.exp (6931 / 10000) < 50000 / 25001 := by
    have hh := Real.exp_bound' (x := (6931 : ℝ) / 10000) (by norm_num) (by norm_num)
      (n := 10) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    linarith
  have hr : (25001 : ℝ) / 50000 ≤ Real.exp (-(6931 / 10000)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [mul_le_mul_of_nonneg_left hexp.le
      (show 0 ≤ (25001 : ℝ) / 50000 by norm_num)]
  have hsums : 1 < ∑ j ∈ Icc 1 14, ((25001 : ℝ) / 50000) ^ j := by
    rw [show Icc 1 14 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hb := endpoint_upper_of_geometric_test (t := 14) (by omega) hlen hs
    (by norm_num) hr hsums
  have hb' : (6931 : ℝ) * N < 10000 * n + 97034 := by linarith
  exact_mod_cast hb'


private theorem fermat_power {p n i : ℕ} (hp : p.Prime) (hd : p - 1 ∣ n)
    (hi : ¬ p ∣ i) : (i : ZMod p) ^ n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (i : ZMod p) ≠ 0 := fun h => hi ((ZMod.natCast_eq_zero_iff i p).mp h)
  obtain ⟨a, ha⟩ := hd
  rw [ha, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow]

private theorem prime_prefix_count {p n m : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hm : 0 < m) :
    (∑ i ∈ Ico 1 m, (i : ZMod p) ^ n) = (((m - 1) - (m - 1) / p : ℕ) : ZMod p) := by
  classical
  have hinterval : Ico 1 m = Ioc 0 (m - 1) := by
    ext i
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [hinterval]
  have hcard := card_filter_add_card_filter_not
    (s := Ioc 0 (m - 1)) (p := fun i => p ∣ i)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at hcard
  rw [show (m - 1) - (m - 1) / p = #{i ∈ Ioc 0 (m - 1) | ¬ p ∣ i} by omega]
  calc
    _ = ∑ _i ∈ (Ioc 0 (m - 1)).filter (fun i => ¬ p ∣ i), (1 : ZMod p) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : p ∣ i
      · simp [hi, (ZMod.natCast_eq_zero_iff i p).mpr hi, hn.ne']
      · simpa [hi] using fermat_power hp hd hi
    _ = _ := by simp

/-- For any prime whose predecessor divides the exponent, the difference
between the prefix counts is congruent to the contribution of the endpoint. -/
theorem prime_prefix_congruence {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - 1) - (N - 1) / p) ≡ ((k - 1) - (k - 1) / p) + (if p ∣ N then 0 else 1)
      [MOD p] := by
  have hcast : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) = (N : ZMod p) ^ n := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ZMod p)) he
  have hend : (N : ZMod p) ^ n = ((if p ∣ N then 0 else 1 : ℕ) : ZMod p) := by
    by_cases h : p ∣ N
    · simp [h, (ZMod.natCast_eq_zero_iff N p).mpr h, hn.ne']
    · simpa [h] using fermat_power hp hd h
  have hsum := sum_Ico_consecutive (fun i : ℕ => (i : ZMod p) ^ n)
    (show 1 ≤ k by omega) hkN
  rw [hcast, hend, prime_prefix_count hp hn hd hk,
    prime_prefix_count hp hn hd (hk.trans_le hkN)] at hsum
  rw [← Nat.cast_add] at hsum
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hsum.symm

/-- The suffix count computed from its length alone differs from the
actual count by at most one. The endpoint contributes at most one more. -/
theorem prime_suffix_count_mod_le_two {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - k) - (N - k) / p) % p ≤ 2 := by
  let a := k - 1
  let L := N - k
  let carry := (a + L) / p - (a / p + L / p)
  let endpoint := if p ∣ N then 0 else 1
  have ha : N - 1 = a + L := by dsimp [a, L]; omega
  have hlo : a / p + L / p ≤ (a + L) / p := Nat.div_add_div_le_add_div
  have hhi := Nat.add_div_le_div_add_div_add_one a L p
  have hcarry : carry ≤ 1 := by dsimp [carry]; omega
  have hend : endpoint ≤ 1 := by dsimp [endpoint]; split <;> decide
  have hrel : (a + L - (a + L) / p) + carry = (a - a / p) + (L - L / p) := by
    have := Nat.div_le_self a p
    have := Nat.div_le_self L p
    have := Nat.div_le_self (a + L) p
    dsimp [carry]
    omega
  have h := (prime_prefix_congruence hp hn hd hk hkN he).add_right carry
  change ((N - 1) - (N - 1) / p) + carry ≡ (a - a / p) + endpoint + carry [MOD p] at h
  rw [ha, hrel, Nat.add_assoc] at h
  have hmod := Nat.ModEq.add_left_cancel' (a - a / p) h
  change (L - L / p) % p = (endpoint + carry) % p at hmod
  rw [hmod]
  exact (Nat.mod_le _ _).trans (by omega)

/-- The nonmultiple count computed from a length is periodic modulo
the divisor, with period the square of the divisor. -/
theorem prefix_count_mod_square {p : ℕ} (hp : 0 < p) (a : ℕ) :
    (a - a / p) % p = (a % (p * p) - a % (p * p) / p) % p := by
  let r := a % (p * p)
  let q := p * (a / (p * p))
  have ha : a = r + q * p := by
    dsimp [r, q]
    rw [mul_comm p (a / (p * p)), mul_assoc, mul_comm (a / (p * p))]
    exact (Nat.mod_add_div a (p * p)).symm
  have hd : a / p = r / p + q := by
    rw [ha, mul_comm q p, Nat.add_mul_div_left _ _ hp]
  have hr := Nat.div_le_self r p
  have hq : q ≤ q * p := by
    simpa using Nat.mul_le_mul_left q (show 1 ≤ p by omega)
  have hc : a - a / p = (r - r / p) + (q * p - q) := by omega
  have hz : (q * p - q) % p = 0 := by
    rw [show q * p - q = q * (p - 1) by simp [Nat.mul_sub]]
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨(a / (p * p)) * (p - 1), by dsimp [q]; ring⟩
  rw [hc, Nat.add_mod, hz, add_zero, Nat.mod_mod]

/-- Length residues excluded modulo 25 when four divides the exponent. -/
theorem suffix_length_exclusions_mod_twenty_five {n N k : ℕ}
    (hn : 0 < n) (hd : 4 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - k) % 25 ∉ ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) := by
  have h := prime_prefix_congruence (by decide : Nat.Prime 5) hn hd hk hkN he
  let a : Fin 25 := ⟨(N - 1) % 25, Nat.mod_lt _ (by decide)⟩
  let b : Fin 25 := ⟨(k - 1) % 25, Nat.mod_lt _ (by decide)⟩
  have hN : 5 ∣ N ↔ (a.val + 1) % 5 = 0 := by
    change 5 ∣ N ↔ ((N - 1) % 25 + 1) % 5 = 0
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hlen : (N - k) % 25 = (a.val + 25 - b.val) % 25 := by
    change (N - k) % 25 = ((N - 1) % 25 + 25 - (k - 1) % 25) % 25
    omega
  have htable : ∀ a b : Fin 25,
      ((a.val - a.val / 5) % 5 =
        ((b.val - b.val / 5) + (if (a.val + 1) % 5 = 0 then 0 else 1)) % 5) →
        (a.val + 25 - b.val) % 25 ∉
          ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) := by decide
  rw [hlen]
  apply htable
  change _ % 5 = _ % 5 at h
  have hite : (if 5 ∣ N then 0 else 1 : ℕ) = if (a.val + 1) % 5 = 0 then 0 else 1 := by
    by_cases hdiv : 5 ∣ N
    · simp [hdiv, hN.mp hdiv]
    · have hnot : (a.val + 1) % 5 ≠ 0 := fun hz => hdiv (hN.mpr hz)
      simp [hdiv, hnot]
  rw [prefix_count_mod_square (by decide : 0 < 5) (N - 1), hite, Nat.add_mod, prefix_count_mod_square (by decide : 0 < 5) (k - 1),
    ← Nat.add_mod] at h
  exact h


private theorem even_witness_length {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (he : Even n)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    2 * 2 ^ (padicValNat 2 n + 2) + 2 ≤ N - k := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have ho := odd_endpoint_of_eq hn hN hk hs
  have hsub : ({N - 1, N - 2} : Finset ℕ) ⊆ Ico k N := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hpair := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i ^ n) hsub
    (fun i _ _ => Nat.zero_le _)
  rw [sum_insert (by simp only [mem_singleton]; omega), sum_singleton, hs] at hpair
  have hlen := even_length_bound
    (by omega : 4 ≤ n) he hN hk hpair hs
  rw [Nat.odd_iff.mp ho] at hlen
  have hpow : 0 < (2 : ℕ) ^ (padicValNat 2 n + 2) := by positivity
  omega

/-- The window applies to every witness above exponent three. -/
theorem witness_endpoint_window {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (n : ℝ) < ((N : ℝ) - 1 / 2) * Real.log 2 ∧ 6931 * N < 10000 * n + 97034 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have he := exponent_even hn hN hk hs
  have hlen := even_witness_length hn hN hk he hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := one_le_padicValNat_of_dvd (by omega : n ≠ 0) he.two_dvd
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ padicValNat 2 n + 2 by omega)
  norm_num at hp
  exact ⟨endpoint_log_lower_centered (by omega) (by omega) hs,
    endpoint_upper_of_fourteen_terms (by omega) (by omega) hs⟩

/-- The suffix length is determined by an integral number of dyadic
blocks, with a correction depending on the starting base's parity. -/
theorem witness_length_blocks {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ∃ j : ℕ, 0 < j ∧
      N - k = 2 * 2 ^ (padicValNat 2 n + 2) * j + 3 - k % 2 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have he := exponent_even hn hN hk hs
  have ho := odd_endpoint_of_eq hn hN hk hs
  have hc := OMA.R_OeisA230718_conjecture_R1_H1_R5.length_congruence
    (by omega : 4 ≤ n) he (by omega : k ≤ N) hs
  have hlen := even_witness_length hn hN hk he hs
  have ho' := Nat.odd_iff.mp ho
  have hpow : 0 < (2 : ℕ) ^ (padicValNat 2 n + 2) := by positivity
  rw [ho'] at hc
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ N / 2 - k / 2)).mp hc.symm
  have hcount : N / 2 - k / 2 = 2 ^ (padicValNat 2 n + 2) * j + 1 := by omega
  have hj0 : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    rw [hz, mul_zero] at hcount
    omega
  refine ⟨j, hj0, ?_⟩
  rw [mul_assoc]
  omega

/-- Exponents with odd part seven allow exactly one dyadic block of
odd bases, in addition to the required residue one. -/
theorem seven_times_two_pow_length {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    N - k = 8 * 2 ^ v + 3 - k % 2 := by
  have hpow : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
  have hn : 3 < 7 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (7 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 7)]
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  rw [hval, pow_add] at hlen
  have hscale : 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v := by ring
  rw [hscale] at hlen
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hj1 : j = 1 := by
    by_contra h
    have hmul : 16 * 2 ^ v ≤ (8 * 2 ^ v) * j := by
      calc
        _ = (8 * 2 ^ v) * 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hk1 := (mem_Icc.mp hk).1
    omega
  simpa [hj1] using hlen

private theorem seven_times_two_pow_length_mod {v N k period modulus : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v))
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  have hlen := seven_times_two_pow_length hv hN hk hs
  have hpow : 2 ^ v ≡ 2 ^ (v % period) [MOD modulus] := by
    conv_lhs => rw [← Nat.mod_add_div v period]
    rw [pow_add, pow_mul]
    simpa using (hperiod.pow (v / period)).mul_left (2 ^ (v % period))
  have hsum : N - k = 8 * 2 ^ v + (3 - k % 2) := by omega
  rw [hsum]
  exact (hpow.mul_left 8).add_right (3 - k % 2)

/-- The congruence modulo 25 eliminates six infinite families with odd
part seven and valuation at least two. -/
theorem seven_times_two_pow_valuation_exclusions {v N k : ℕ} (hv : 2 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    v % 20 ∉ ({0, 2, 3, 16, 17, 18} : Finset ℕ) := by
  have hd : 4 ∣ 7 * 2 ^ v := by
    have hpow : 2 ^ 2 ∣ 2 ^ v := pow_dvd_pow 2 hv
    exact dvd_mul_of_dvd_right hpow 7
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hres := suffix_length_exclusions_mod_twenty_five (by positivity) hd
    (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod (by omega) hN hk hs
    (by decide : 2 ^ 20 ≡ 1 [MOD 25])] at hres
  have htable : ∀ a : Fin 20, ∀ b : Fin 2,
      (8 * 2 ^ a.val + (3 - b.val)) % 25 ∉
        ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) →
        a.val ∉ ({0, 2, 3, 16, 17, 18} : Finset ℕ) := by decide
  exact htable ⟨v % 20, Nat.mod_lt _ (by decide)⟩
    ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hres

/-- The suffix length test for a qualifying prime reduces to a
valuation residue and the starting parity. -/
theorem seven_times_two_pow_prime_test {v N k p period : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v))
    (hp : p.Prime) (hd : p - 1 ∣ 7 * 2 ^ v)
    (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hcount := prime_suffix_count_mod_le_two hp (by positivity)
    hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos, seven_times_two_pow_length_mod hv hN hk hs hperiod] at hcount
  exact hcount

/-- For valuation at least four, the length test for the prime 17
depends only on the valuation modulo 136 and the starting parity. -/
theorem seven_times_two_pow_mod_seventeen {v N k : ℕ} (hv : 4 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    let r := (8 * 2 ^ (v % 136) + (3 - k % 2)) % 289
    (r - r / 17) % 17 ≤ 2 :=
  seven_times_two_pow_prime_test (by omega) hN hk hs (by decide : Nat.Prime 17)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7) (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])

set_option maxRecDepth 10000 in
/-- For valuation at least eight, an additional length test uses 257. -/
theorem seven_times_two_pow_mod_two_fifty_seven {v N k : ℕ} (hv : 8 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    let r := (8 * 2 ^ (v % 4112) + (3 - k % 2)) % 66049
    (r - r / 257) % 257 ≤ 2 :=
  seven_times_two_pow_prime_test (by omega) hN hk hs (by decide : Nat.Prime 257)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7) (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])

private def sevenLengthPass (p a b : ℕ) : Prop :=
  let r := (8 * 2 ^ a + (3 - b)) % (p * p)
  (r - r / p) % p ≤ 2

private instance (p a b : ℕ) : Decidable (sevenLengthPass p a b) := by
  unfold sevenLengthPass
  infer_instance

/-- A residue modulo 69,904 is represented as its residue modulo 4,112
and a quotient between zero and sixteen. Both prime tests must allow
the same parity. -/
private def sevenJointResidues : Finset (ℕ × ℕ) :=
  (((range 4112).filter (fun a => ∃ b : Fin 2, sevenLengthPass 257 a b.val)) ×ˢ
    range 17).filter fun (a, q) =>
      ∃ b : Fin 2, sevenLengthPass 257 a b.val ∧
        sevenLengthPass 17 ((a + 4112 * q) % 136) b.val

theorem seven_times_two_pow_joint_residue {v N k : ℕ} (hv : 8 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues := by
  have h257 := seven_times_two_pow_mod_two_fifty_seven hv hN hk hs
  have h17 := seven_times_two_pow_mod_seventeen (by omega) hN hk hs
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  have hv17 : (v % 4112 + 4112 * (v % 69904 / 4112)) % 136 = v % 136 := by omega
  have hlarge : sevenLengthPass 257 (v % 4112) b.val := h257
  have hsmall : sevenLengthPass 17 (v % 136) b.val := h17
  simp only [sevenJointResidues, mem_filter, mem_product, mem_range]
  exact ⟨⟨⟨Nat.mod_lt _ (by decide), ⟨b, hlarge⟩⟩, by omega⟩,
    ⟨b, hlarge, hv17.symm ▸ hsmall⟩⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem seven_joint_residues_below_2029 :
    sevenJointResidues.filter (fun (a, q) => a + 4112 * q < 2029) = ∅ := by decide

private theorem no_exponent_fourteen_in_window :
    ∀ (N k : Fin 35), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 14) ≠ N.val ^ 14 := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- A witness with odd part seven must have valuation at least 2029. -/
theorem seven_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) : 2029 ≤ v := by
  by_contra! hlt
  by_cases hv8 : 8 ≤ v
  · have hm : (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues :=
      seven_times_two_pow_joint_residue hv8 hN hk hs
    have hr : v % 4112 + 4112 * (v % 69904 / 4112) < 2029 := by omega
    have hmem : (v % 4112, v % 69904 / 4112) ∈
        sevenJointResidues.filter (fun (a, q) => a + 4112 * q < 2029) := mem_filter.mpr ⟨hm, hr⟩
    rw [seven_joint_residues_below_2029] at hmem
    exact notMem_empty _ hmem
  by_cases hv4 : 4 ≤ v
  · have h := seven_times_two_pow_mod_seventeen hv4 hN hk hs
    dsimp at h
    have hb := Nat.mod_lt k (by decide : 0 < 2)
    generalize k % 2 = b at hb h
    interval_cases v <;> interval_cases b <;> norm_num at h
  by_cases hv2 : 2 ≤ v
  · have h := seven_times_two_pow_valuation_exclusions hv2 hN hk hs
    interval_cases v <;> norm_num at h
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  obtain ⟨_, hk2⟩ := mem_Icc.mp hk
  rw [hv1] at hs hu
  norm_num at hs hu
  exact no_exponent_fourteen_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs

private theorem two_pow_65537_square (v : ℕ) :
    2 ^ v ≡ 2 ^ (v % 32) * (1 + 4294967295 * (v / 32)) [MOD 4295098369] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  change (2 : ZMod 4295098369) ^ v =
    2 ^ (v % 32) * (1 + 4294967295 * (↑(v / 32) : ZMod 4295098369))
  conv_lhs => rw [← Nat.mod_add_div v 32]
  rw [pow_add, pow_mul]
  congr 1
  generalize v / 32 = q
  have hb : (2 : ZMod 4295098369) ^ 32 = 1 + 4294967295 := by reduce_mod_char
  have hz : (4294967295 : ZMod 4295098369) ^ 2 = 0 := by reduce_mod_char
  rw [hb]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (q : ZMod 4295098369) * hz

private def sevenLengthPass65537 (v b : ℕ) : Prop :=
  let r := (8 * 2 ^ (v % 32) * (1 + 4294967295 * (v / 32)) + (3 - b)) % 4295098369
  (r - r / 65537) % 65537 ≤ 2

private instance (v b : ℕ) : Decidable (sevenLengthPass65537 v b) := by
  unfold sevenLengthPass65537
  infer_instance

private theorem seven_times_two_pow_mod_65537 {v N k : ℕ} (hv : 16 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    sevenLengthPass65537 v (k % 2) := by
  have hd : 65537 - 1 ∣ 7 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp : Nat.Prime 65537 := by norm_num
  have hcount := prime_suffix_count_mod_le_two hp (by positivity) hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hlen := seven_times_two_pow_length (by omega) hN hk hs
  have hsum : N - k = 8 * 2 ^ v + (3 - k % 2) := by omega
  have hmod := ((two_pow_65537_square v).mul_left 8).add_right (3 - k % 2)
  change (8 * 2 ^ v + (3 - k % 2)) % (65537 * 65537) =
    (8 * (2 ^ (v % 32) * (1 + 4294967295 * (v / 32))) + (3 - k % 2)) %
      (65537 * 65537) at hmod
  rw [hsum, hmod, ← mul_assoc] at hcount
  exact hcount

private def sevenEarlyResidues : Finset ((ℕ × ℕ) × ℕ) :=
  (sevenJointResidues ×ˢ range 16).filter fun ((a, q), t) =>
    let v := a + 4112 * q + 69904 * t
    v < 1056773 ∧ ∃ b : Fin 2, sevenLengthPass 257 a b.val ∧
      sevenLengthPass 17 (v % 136) b.val ∧ sevenLengthPass65537 v b.val ∧
        (8 * 2 ^ (v % 20) + (3 - b.val)) % 25 ∉
          ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem seven_early_residues_empty : sevenEarlyResidues = ∅ := by decide

set_option maxRecDepth 10000 in
/-- Four prime-square tests give a valuation lower bound above one million. -/
theorem seven_times_two_pow_valuation_lower_65537 {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) : 1056773 ≤ v := by
  by_contra! hlt
  have hv16 : 16 ≤ v := by
    have := seven_times_two_pow_valuation_lower hv hN hk hs
    omega
  have hj : (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues :=
    seven_times_two_pow_joint_residue (by omega) hN hk hs
  have h257 := seven_times_two_pow_mod_two_fifty_seven (by omega) hN hk hs
  have h17 := seven_times_two_pow_mod_seventeen (by omega) hN hk hs
  have h65537 := seven_times_two_pow_mod_65537 hv16 hN hk hs
  have hd : 4 ∣ 7 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 2 ≤ v)) 7
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have h5 := suffix_length_exclusions_mod_twenty_five (by positivity) hd
    (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod hv hN hk hs (by decide : 2 ^ 20 ≡ 1 [MOD 25])] at h5
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  have hvdecomp : v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) = v := by
    omega
  have hm : ((v % 4112, v % 69904 / 4112), v / 69904) ∈ sevenEarlyResidues := by
    simp only [sevenEarlyResidues, mem_filter, mem_product, mem_range, hvdecomp]
    exact ⟨⟨hj, by omega⟩, hlt, ⟨b, h257, h17, h65537, h5⟩⟩
  rw [seven_early_residues_empty] at hm
  exact notMem_empty _ hm



/-- Necessary conditions for every suffix witness above exponent three. -/
def H1 : Prop :=
  ∀ n N k : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N - 2) →
    (∑ i ∈ Ico k N, i ^ n) = N ^ n →
    Even n ∧ 6931 * N < 10000 * n + 97034 ∧
      (∀ v : ℕ, 0 < v → n = 7 * 2 ^ v → 1056773 ≤ v)

theorem restrictions : H1 := by
  intro n N k hn hN hk he
  refine ⟨exponent_even hn hN hk he, (witness_endpoint_window hn hN hk he).2, ?_⟩
  intro v hv hnv
  subst n
  exact seven_times_two_pow_valuation_lower_65537 hv hN hk he

/-- It suffices to find a witness satisfying the stronger restrictions. -/
def H2 : Prop :=
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N - 2) ∧
      (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n ∧ (∑ i ∈ Ico k N, i ^ n) = N ^ n ∧
      Even n ∧ 6931 * N < 10000 * n + 97034 ∧
      (∀ v : ℕ, 0 < v → n = 7 * 2 ^ v → 1056773 ≤ v)

theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1_H1_R5.H2 := by
  intro hrestrictions hsearch htest
  obtain ⟨n, N, k, hn, hN, hk, hp, he, _, _, _⟩ := hsearch
  have heven := (hrestrictions n N k hn hN hk he).1
  exact ⟨n, N, k, hn, hN, hk, hp, he, fun _ => htest n k N (by omega) heven hN hk hp he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R5_H2_R1
