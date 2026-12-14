import OMAReductions.R_OeisA230718_conjecture_R1_H1_R6
import Mathlib

/-! Restrictions on the suffix search from parity, endpoint bounds and prime-square residues. -/

-- The odd-endpoint and short-suffix arguments are adapted from the landed
-- reductions R1.H1.R1 and R1.H1.R4.
open Finset

namespace OMA.R_OeisA230718_conjecture_R1_H1_R6_H2_R1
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
  have hc : c ≡ N%2 [MOD M] := length_congruence hn he (by omega) hs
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


/-- The two last powers give a stronger endpoint bound when the exponent
is even: apply the linear power-drop estimate to each half power and square. -/
theorem even_endpoint_bound {n N : ℕ} (hn : 0 < n) (he : Even n) (hN : 0 < N)
    (hpair : (N-1)^n + (N-2)^n ≤ N^n) : 3*N < 8*n := by
  obtain ⟨m, hm⟩ := he
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*2 := by omega
  rw [hn', pow_mul, pow_mul, pow_mul] at hpair
  by_contra! h
  have h₁ := OMA.R_OeisA230718_conjecture_R1.power_drop N 1 r
  have h₂ := OMA.R_OeisA230718_conjecture_R1.power_drop N 2 r
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb₁ := Nat.mul_le_mul_right (N^r) (show 16*(r+1) ≤ 3*N by omega)
  have hb₂ := Nat.mul_le_mul_right (N^r) (show 32*(r+1) ≤ 6*N by omega)
  have hc₁ : 13*V ≤ 16*(N-1)^(r+1) := by
    change V ≤ (N-1)^(r+1) + (r+1)*1*N^r at h₁
    nlinarith only [h₁, hb₁, heq]
  have hc₂ : 10*V ≤ 16*(N-2)^(r+1) := by
    change V ≤ (N-2)^(r+1) + (r+1)*2*N^r at h₂
    nlinarith only [h₂, hb₂, heq]
  have hsq₁ := Nat.pow_le_pow_left hc₁ 2
  have hsq₂ := Nat.pow_le_pow_left hc₂ 2
  have hV : 0 < V^2 := pow_pos (pow_pos hN _) _
  change ((N-1)^(r+1))^2 + ((N-2)^(r+1))^2 ≤ V^2 at hpair
  nlinarith only [hsq₁, hsq₂, hpair, hV]

/-- Even exponents that are powers of two or three times a power of two
cannot occur. More precisely, the odd part of the exponent exceeds three. -/
theorem even_exponent_bound {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2)) (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : 3*2^(padicValNat 2 n) < n := by
  have hlo := (mem_Icc.mp hk).1
  have hlen := even_length_bound hn he hN hk hpair hs
  have htop := even_endpoint_bound (by omega) he (by omega) hpair
  rw [pow_add] at hlen
  norm_num only [show (2:ℕ)^2 = 4 by decide] at hlen
  omega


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

/-- The suffix's nonmultiple count computed from its length alone
determines which endpoint residues are possible. -/
theorem prime_suffix_count_endpoint_mod {p n N k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - k) - (N - k) / p) % p =
      if N % p = 0 then 0 else if N % p ≤ (N - k) % p then 2 else 1 := by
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
  let t := (a + L) % p
  have ht := Nat.mod_lt (a + L) hp.pos
  have hnext : N % p = (t + 1) % p := by
    calc
      _ = (a + L + 1) % p := congrArg (· % p) (by omega)
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hcarry_iff : carry = (if t < L % p then 1 else 0) := by
    by_cases hc : p ≤ a % p + L % p
    · have hdiv := Nat.add_div_eq_of_le_mod_add_mod hc hp.pos
      have hsum := Nat.add_mod_add_of_le_add_mod hc
      have hta := Nat.mod_lt a hp.pos
      have hh : t < L % p := by dsimp [t]; omega
      simp [carry, hdiv, hh]
    · have hc' : a % p + L % p < p := by omega
      have hdiv := Nat.add_div_eq_of_add_mod_lt hc'
      have hsum := Nat.add_mod_of_add_mod_lt hc'
      have hh : ¬ t < L % p := by dsimp [t]; omega
      simp [carry, hdiv, hh]
  have hlt : endpoint + carry < p := by omega
  change (L - L / p) % p = _
  rw [hmod, Nat.mod_eq_of_lt hlt]
  by_cases hN : N % p = 0
  · have hn1 : t + 1 = p := by
      by_contra hne
      have ht' : t + 1 < p := by dsimp [t]; omega
      rw [Nat.mod_eq_of_lt ht', hN] at hnext
      omega
    have hr := Nat.mod_lt L hp.pos
    have hnocarry : ¬ t < L % p := by omega
    have hdiv : p ∣ N := Nat.dvd_of_mod_eq_zero hN
    simp [endpoint, hN, hdiv, hcarry_iff, hnocarry]
  · have hn1 : t + 1 < p := by
      by_contra! hge
      have heq : t + 1 = p := by dsimp [t] at *; omega
      rw [heq, Nat.mod_self] at hnext
      exact hN hnext
    rw [Nat.mod_eq_of_lt hn1] at hnext
    have hdiv : ¬ p ∣ N := fun h => hN (Nat.mod_eq_zero_of_dvd h)
    have hle : t < L % p ↔ N % p ≤ L % p := by omega
    simp only [endpoint, hdiv, if_false, hN, hcarry_iff, hle]
    change 1 + (if N % p ≤ L % p then 1 else 0) = _
    split <;> decide

/-- The nonmultiple count computed from the length has residue at most two. -/
theorem prime_suffix_count_mod_le_two {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - k) - (N - k) / p) % p ≤ 2 := by
  by_cases h : 3 ≤ p
  · rw [prime_suffix_count_endpoint_mod hp h hn hd hk hkN he]
    split <;> (try split) <;> decide
  · exact (Nat.mod_lt _ hp.pos).le.trans (by omega)

/-- The suffix length minus its number of multiples of an endpoint prime
is divisible by that prime when its predecessor divides the exponent. -/
theorem prime_dvd_suffix_nonmultiples {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hpN : p ∣ N) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    p ∣ (N - k) - (N - k) / p := by
  classical
  have hNz : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  have hzero : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) = 0 := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod p)) he
    simpa only [Nat.cast_sum, Nat.cast_pow, hNz, zero_pow hn.ne'] using hcast
  have hinterval : Ico 1 (N + 1 - k) = Ioc 0 (N - k) := by
    ext j
    simp only [mem_Ico, mem_Ioc]
    omega
  have hreflect := sum_Ico_reflect (fun j : ℕ => if p ∣ j then (0 : ZMod p) else 1)
    k (m := N) (n := N) (by omega)
  rw [show N + 1 - N = 1 by omega, hinterval] at hreflect
  have hpowers : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) =
      ∑ i ∈ Ico k N, (if p ∣ N - i then (0 : ZMod p) else 1) := by
    apply sum_congr rfl
    intro i hi
    have hcast : ((N - i : ℕ) : ZMod p) = -(i : ZMod p) := by
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le, hNz, zero_sub]
    have hiff : p ∣ N - i ↔ (i : ZMod p) = 0 := by
      rw [← ZMod.natCast_eq_zero_iff, hcast, neg_eq_zero]
    by_cases h : p ∣ N - i
    · simp [h, hiff.mp h, hn.ne']
    · rw [if_neg h]
      exact fermat_power hp hd (fun hi => h (hiff.mpr ((ZMod.natCast_eq_zero_iff i p).mpr hi)))
  have hcard : #{j ∈ Ioc 0 (N - k) | ¬ p ∣ j} = (N - k) - (N - k) / p := by
    have h := card_filter_add_card_filter_not (s := Ioc 0 (N - k)) (p := fun j => p ∣ j)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at h
    omega
  have hsum : (∑ j ∈ Ioc 0 (N - k), (if p ∣ j then (0 : ZMod p) else 1)) =
      (((N - k) - (N - k) / p : ℕ) : ZMod p) := by
    rw [← hcard]
    calc
      _ = ∑ _j ∈ (Ioc 0 (N - k)).filter (fun j => ¬ p ∣ j), (1 : ZMod p) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : p ∣ j <;> simp [h]
      _ = _ := by simp
  rw [hpowers, hreflect, hsum] at hzero
  exact (ZMod.natCast_eq_zero_iff _ _).mp hzero

/-- If the predecessor of an endpoint prime divides the exponent, a matching
suffix must contain strictly more terms than that prime. -/
theorem prime_lt_suffix_length {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hpN : p ∣ N) (hkN : k + 2 ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : p < N - k := by
  have h := prime_dvd_suffix_nonmultiples hp hn hd hpN (by omega) he
  by_contra! hle
  by_cases hlt : N - k < p
  · rw [Nat.div_eq_of_lt hlt, Nat.sub_zero] at h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h)
  · have heq : N - k = p := by omega
    rw [heq, Nat.div_self hp.pos] at h
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) h
    omega

/-- An even-exponent witness whose endpoint is divisible by three has
suffix length congruent to zero, four or eight modulo nine. -/
theorem suffix_length_mod_nine {n N k : ℕ} (hn : 0 < n) (heven : Even n)
    (hN : 3 ∣ N) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - k) % 9 = 0 ∨ (N - k) % 9 = 4 ∨ (N - k) % 9 = 8 := by
  have hd : 3 - 1 ∣ n := heven.two_dvd
  have h := Nat.dvd_iff_mod_eq_zero.mp
    (prime_dvd_suffix_nonmultiples (by decide : Nat.Prime 3) hn hd hN hkN he)
  generalize N - k = L at h ⊢
  have hr := Nat.mod_lt L (by decide : 0 < 3)
  have hq := Nat.mod_lt (L / 3) (by decide : 0 < 3)
  have hdecomp : L = 9 * (L / 3 / 3) + 3 * (L / 3 % 3) + L % 3 := by
    have := Nat.mod_add_div L 3
    have := Nat.mod_add_div (L / 3) 3
    omega
  have hres : L % 9 = 3 * (L / 3 % 3) + L % 3 := by omega
  have hsum : L - L / 3 = 6 * (L / 3 / 3) + (2 * (L / 3 % 3) + L % 3) := by
    have := Nat.mod_add_div (L / 3) 3
    omega
  have hz : (6 * (L / 3 / 3)) % 3 = 0 := by omega
  rw [hsum, Nat.add_mod, hz, zero_add, Nat.mod_mod] at h
  rw [hres]
  generalize L % 3 = r at hr h ⊢
  generalize L / 3 % 3 = q at hq h ⊢
  interval_cases r <;> interval_cases q <;> norm_num at h <;> norm_num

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

/-- Every positive even-exponent witness excludes the length residues
three and five modulo nine. -/
theorem suffix_length_not_three_or_five {n N k : ℕ} (hn : 0 < n) (heven : Even n)
    (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - k) % 9 ≠ 3 ∧ (N - k) % 9 ≠ 5 := by
  have hd : 3 - 1 ∣ n := heven.two_dvd
  have h := prime_prefix_congruence (by decide : Nat.Prime 3) hn hd hk hkN he
  let a : Fin 9 := ⟨(N - 1) % 9, Nat.mod_lt _ (by decide)⟩
  let b : Fin 9 := ⟨(k - 1) % 9, Nat.mod_lt _ (by decide)⟩
  have hN : 3 ∣ N ↔ (a.val + 1) % 3 = 0 := by
    change 3 ∣ N ↔ ((N - 1) % 9 + 1) % 3 = 0
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hlen : (N - k) % 9 = (a.val + 9 - b.val) % 9 := by
    change (N - k) % 9 = ((N - 1) % 9 + 9 - (k - 1) % 9) % 9
    omega
  have htable : ∀ a b : Fin 9,
      ((a.val - a.val / 3) % 3 =
        ((b.val - b.val / 3) + (if (a.val + 1) % 3 = 0 then 0 else 1)) % 3) →
        (a.val + 9 - b.val) % 9 ≠ 3 ∧ (a.val + 9 - b.val) % 9 ≠ 5 := by decide
  rw [hlen]
  apply htable
  change _ % 3 = _ % 3 at h
  have hite : (if 3 ∣ N then 0 else 1 : ℕ) = if (a.val + 1) % 3 = 0 then 0 else 1 := by
    by_cases hdiv : 3 ∣ N
    · simp [hdiv, hN.mp hdiv]
    · have hnot : (a.val + 1) % 3 ≠ 0 := fun hz => hdiv (hN.mpr hz)
      simp [hdiv, hnot]
  rw [prefix_count_mod_square (by decide : 0 < 3) (N - 1), hite, Nat.add_mod, prefix_count_mod_square (by decide : 0 < 3) (k - 1),
    ← Nat.add_mod] at h
  exact h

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

/-- A prime right endpoint cannot be one more than a divisor of the
exponent. -/
theorem prime_endpoint_pred_not_dvd {n N k : ℕ} (hN : N.Prime) (hn : 0 < n)
    (hkN : k + 2 ≤ N) (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ¬ N - 1 ∣ n := by
  intro hd
  have := prime_lt_suffix_length hN hn hd (dvd_refl N) hkN he
  omega

private theorem witness_last_pair {n N k : ℕ} (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hsub : ({N - 1, N - 2} : Finset ℕ) ⊆ Ico k N := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hpair := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i ^ n) hsub
    (fun i _ _ => Nat.zero_le _)
  rw [sum_insert (by simp only [mem_singleton]; omega), sum_singleton, hs] at hpair
  exact hpair

private theorem even_witness_length {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (he : Even n)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    2 * 2 ^ (padicValNat 2 n + 2) + 2 ≤ N - k := by
  have ho := odd_endpoint_of_eq hn hN hk hs
  have hlen := even_length_bound
    (by omega : 4 ≤ n) he hN hk (witness_last_pair hN hk hs) hs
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

private theorem no_exponent_ten_in_window :
    ∀ (m : Fin 10) (k : Fin 11),
      (∑ i ∈ Ico k.val (m.val + 19), i ^ 10) ≠ (m.val + 19) ^ 10 := by
  decide +kernel

private theorem no_exponent_twenty_in_window :
    ∀ (m : Fin 8) (k : Fin 9),
      (∑ i ∈ Ico k.val (m.val + 35), i ^ 20) ≠ (m.val + 35) ^ 20 := by
  decide +kernel

private theorem no_exponent_forty_in_window :
    ∀ (m : Fin 5) (k : Fin 6),
      (∑ i ∈ Ico k.val (m.val + 67), i ^ 40) ≠ (m.val + 67) ^ 40 := by
  decide +kernel

/-- No positive power of two times five can be the exponent of a witness. -/
theorem no_exponent_five_times_two_pow {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) :
    (∑ i ∈ Ico k N, i ^ (5 * 2 ^ v)) ≠ N ^ (5 * 2 ^ v) := by
  intro hs
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 3 < 5 * 2 ^ v := by
    have := pow_pos (by decide : 0 < (2 : ℕ)) v
    omega
  have he := exponent_even hn hN hk hs
  have hlen := even_witness_length hn hN hk he hs
  have hval : padicValNat 2 (5 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
  rw [hval, pow_add] at hlen
  norm_num only [show (2 : ℕ) ^ 2 = 4 by decide] at hlen
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hv4 : v < 4 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hpow
    omega
  interval_cases v
  · norm_num at hs hu hlen
    exact no_exponent_ten_in_window ⟨N - 19, by omega⟩ ⟨k, by omega⟩
      (by change (∑ i ∈ Ico k (N - 19 + 19), i ^ 10) = (N - 19 + 19) ^ 10
          rwa [Nat.sub_add_cancel (by omega : 19 ≤ N)])
  · norm_num at hs hu hlen
    exact no_exponent_twenty_in_window ⟨N - 35, by omega⟩ ⟨k, by omega⟩
      (by change (∑ i ∈ Ico k (N - 35 + 35), i ^ 20) = (N - 35 + 35) ^ 20
          rwa [Nat.sub_add_cancel (by omega : 35 ≤ N)])
  · norm_num at hs hu hlen
    exact no_exponent_forty_in_window ⟨N - 67, by omega⟩ ⟨k, by omega⟩
      (by change (∑ i ∈ Ico k (N - 67 + 67), i ^ 40) = (N - 67 + 67) ^ 40
          rwa [Nat.sub_add_cancel (by omega : 67 ≤ N)])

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
  have hc := length_congruence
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

private theorem one_dyadic_block_length {n v N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hval : padicValNat 2 n = v) (hcap : 10000 * n + 97034 ≤ 6931 * (16 * 2 ^ v + 3)) :
    N - k = 8 * 2 ^ v + 3 - k % 2 := by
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
  exact one_dyadic_block_length hn hN hk hs hval (by omega)

private theorem block_length_mod {j v N k period modulus : ℕ}
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * j * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  have hpow : 2 ^ v ≡ 2 ^ (v % period) [MOD modulus] := by
    conv_lhs => rw [← Nat.mod_add_div v period]
    rw [pow_add, pow_mul]
    simpa using (hperiod.pow (v / period)).mul_left (2 ^ (v % period))
  have hsum : N - k = 8 * j * 2 ^ v + (3 - k % 2) := by omega
  rw [hsum]
  exact (hpow.mul_left (8 * j)).add_right (3 - k % 2)

private theorem one_block_length_mod {v N k period modulus : ℕ}
    (hlen : N - k = 8 * 2 ^ v + 3 - k % 2)
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  simpa only [mul_one] using block_length_mod (j := 1) (by simpa only [mul_one] using hlen) hperiod

private theorem seven_times_two_pow_length_mod {v N k period modulus : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v))
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  exact one_block_length_mod (seven_times_two_pow_length hv hN hk hs) hperiod

/-- For odd part seven, a right endpoint divisible by three restricts both
the valuation of the exponent and the parity of the starting base. -/
theorem seven_times_two_pow_endpoint_three {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (hthree : 3 ∣ N)
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    ((v % 6 = 1 ∨ v % 6 = 4) ∧ k % 2 = 1) ∨
    ((v % 6 = 2 ∨ v % 6 = 3) ∧ k % 2 = 0) := by
  have heven : Even (7 * 2 ^ v) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 7
  have hres := suffix_length_mod_nine (by positivity) heven hthree
    (by have := (mem_Icc.mp hk).2; omega) hs
  rw [seven_times_two_pow_length_mod hv hN hk hs (by decide : 2 ^ 6 ≡ 1 [MOD 9])] at hres
  have hvmod := Nat.mod_lt v (by decide : 0 < 6)
  have hkmod := Nat.mod_lt k (by decide : 0 < 2)
  generalize v % 6 = a at hvmod hres ⊢
  generalize k % 2 = b at hkmod hres ⊢
  interval_cases a <;> interval_cases b <;> norm_num at hres <;> norm_num

/-- Two valuation classes prescribe the starting parity at every endpoint. -/
theorem seven_times_two_pow_start_parity {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    (v % 6 = 3 → k % 2 = 0) ∧ (v % 6 = 4 → k % 2 = 1) := by
  have heven : Even (7 * 2 ^ v) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 7
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hres := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod hv hN hk hs (by decide : 2 ^ 6 ≡ 1 [MOD 9])] at hres
  have hkmod := Nat.mod_lt k (by decide : 0 < 2)
  generalize k % 2 = b at hkmod hres ⊢
  constructor <;> intro hvmod <;> rw [hvmod] at hres <;>
    interval_cases b <;> norm_num at hres <;> norm_num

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

/-- Together the congruences modulo nine and 25 eliminate five additional
valuation classes for odd part seven. -/
theorem seven_times_two_pow_combined_exclusions {v N k : ℕ} (hv : 2 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    v % 60 ∉ ({4, 10, 15, 21, 45} : Finset ℕ) := by
  have hd : 4 ∣ 7 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7
  have heven : Even (7 * 2 ^ v) := even_iff_two_dvd.mpr (dvd_trans (by decide) hd)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hnine := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
  have htwentyfive := suffix_length_exclusions_mod_twenty_five (by positivity) hd
    (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod (by omega) hN hk hs
    (by decide : 2 ^ 60 ≡ 1 [MOD 9])] at hnine
  rw [seven_times_two_pow_length_mod (by omega) hN hk hs
    (by decide : 2 ^ 60 ≡ 1 [MOD 25])] at htwentyfive
  have htable : ∀ a : Fin 60, ∀ b : Fin 2,
      (8 * 2 ^ a.val + (3 - b.val)) % 9 ≠ 3 →
      (8 * 2 ^ a.val + (3 - b.val)) % 9 ≠ 5 →
      (8 * 2 ^ a.val + (3 - b.val)) % 25 ∉
        ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) →
        a.val ∉ ({4, 10, 15, 21, 45} : Finset ℕ) := by decide
  exact htable ⟨v % 60, Nat.mod_lt _ (by decide)⟩
    ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hnine.1 hnine.2 htwentyfive

private theorem block_prime_test {j n v N k p period : ℕ}
    (hn : 0 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hp : p.Prime) (hd : p - 1 ∣ n) (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * j * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hcount := prime_suffix_count_mod_le_two hp hn
    hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos, block_length_mod hlen hperiod] at hcount
  exact hcount

private theorem one_block_prime_test {n v N k p period : ℕ}
    (hn : 0 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v + 3 - k % 2)
    (hp : p.Prime) (hd : p - 1 ∣ n) (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  simpa only [mul_one] using block_prime_test (j := 1) hn hN hk hs
    (by simpa only [mul_one] using hlen) hp hd hperiod

/-- The suffix length test for a qualifying prime reduces to a
valuation residue and the starting parity. -/
theorem seven_times_two_pow_prime_test {v N k p period : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v))
    (hp : p.Prime) (hd : p - 1 ∣ 7 * 2 ^ v)
    (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  exact one_block_prime_test (by positivity) hN hk hs
    (seven_times_two_pow_length hv hN hk hs) hp hd hperiod

/-- For valuation at least four, the length test for the prime 17
depends only on the valuation modulo 136 and the starting parity. -/
theorem seven_times_two_pow_mod_seventeen {v N k : ℕ} (hv : 4 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    let r := (8 * 2 ^ (v % 136) + (3 - k % 2)) % 289
    (r - r / 17) % 17 ≤ 2 :=
  seven_times_two_pow_prime_test (by omega) hN hk hs (by decide : Nat.Prime 17)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7) (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])

/-- Exactly 32 valuation residues admit at least one starting parity
in the necessary test for the prime 17. -/
theorem seven_times_two_pow_mod_seventeen_residue_count :
    ((range 136).filter fun a =>
      ∃ b : Fin 2, let r := (8 * 2 ^ a + (3 - b.val)) % 289
        (r - r / 17) % 17 ≤ 2).card = 32 := by decide

set_option maxRecDepth 10000 in
/-- For valuation at least eight, an additional length test uses 257. -/
theorem seven_times_two_pow_mod_two_fifty_seven {v N k : ℕ} (hv : 8 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    let r := (8 * 2 ^ (v % 4112) + (3 - k % 2)) % 66049
    (r - r / 257) % 257 ≤ 2 :=
  seven_times_two_pow_prime_test (by omega) hN hk hs (by decide : Nat.Prime 257)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7) (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Exactly 64 valuation residues pass the necessary test for 257
with at least one starting parity. -/
theorem seven_times_two_pow_mod_two_fifty_seven_residue_count :
    ((range 4112).filter fun a =>
      ∃ b : Fin 2, let r := (8 * 2 ^ a + (3 - b.val)) % 66049
        (r - r / 257) % 257 ≤ 2).card = 64 := by decide

private def blockLengthPass (j p a b : ℕ) : Prop :=
  let r := (8 * j * 2 ^ a + (3 - b)) % (p * p)
  (r - r / p) % p ≤ 2

private instance (j p a b : ℕ) : Decidable (blockLengthPass j p a b) := by
  unfold blockLengthPass
  infer_instance

private abbrev oneBlockLengthPass := blockLengthPass 1

/-- A residue modulo 69,904 is represented as its residue modulo 4,112
and a quotient between zero and sixteen. Both prime tests must allow
the same parity. -/
private def blockJointResidues (j : ℕ) : Finset (ℕ × ℕ) :=
  (((range 4112).filter (fun a => ∃ b : Fin 2, blockLengthPass j 257 a b.val)) ×ˢ
    range 17).filter fun (a, q) =>
      ∃ b : Fin 2, blockLengthPass j 257 a b.val ∧
        blockLengthPass j 17 ((a + 4112 * q) % 136) b.val

private def sevenJointResidues : Finset (ℕ × ℕ) := blockJointResidues 1

private theorem block_joint_residue {j v k : ℕ}
    (h257 : blockLengthPass j 257 (v % 4112) (k % 2))
    (h17 : blockLengthPass j 17 (v % 136) (k % 2)) :
    (v % 4112, v % 69904 / 4112) ∈ blockJointResidues j := by
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  have hv17 : (v % 4112 + 4112 * (v % 69904 / 4112)) % 136 = v % 136 := by omega
  have hlarge : blockLengthPass j 257 (v % 4112) b.val := h257
  have hsmall : blockLengthPass j 17 (v % 136) b.val := h17
  simp only [blockJointResidues, mem_filter, mem_product, mem_range]
  exact ⟨⟨⟨Nat.mod_lt _ (by decide), ⟨b, hlarge⟩⟩, by omega⟩,
    ⟨b, hlarge, hv17.symm ▸ hsmall⟩⟩

set_option maxRecDepth 10000 in
private theorem one_block_joint_residue {v k : ℕ}
    (h257 : oneBlockLengthPass 257 (v % 4112) (k % 2))
    (h17 : oneBlockLengthPass 17 (v % 136) (k % 2)) :
    (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues := by
  change _ ∈ blockJointResidues 1
  exact block_joint_residue (j := 1) (v := v) (k := k) h257 h17

set_option maxRecDepth 10000 in
theorem seven_times_two_pow_joint_residue {v N k : ℕ} (hv : 8 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues := by
  have h257 : oneBlockLengthPass 257 (v % 4112) (k % 2) :=
    seven_times_two_pow_mod_two_fifty_seven hv hN hk hs
  have h17 : oneBlockLengthPass 17 (v % 136) (k % 2) :=
    seven_times_two_pow_mod_seventeen (by omega) hN hk hs
  exact one_block_joint_residue (v := v) (k := k) h257 h17

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
/-- The two tests leave 224 residue classes out of their common period. -/
theorem seven_joint_residue_count : sevenJointResidues.card = 224 := by decide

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

private theorem two_pow_linear_mod {m period c : ℕ} (v : ℕ)
    (hb : 2 ^ period ≡ 1 + c [MOD m]) (hz : c ^ 2 % m = 0) :
    2 ^ v ≡ 2 ^ (v % period) * (1 + c * (v / period)) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hb' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  have hz' := (ZMod.natCast_eq_zero_iff (c ^ 2) m).mpr (Nat.dvd_of_mod_eq_zero hz)
  push_cast at hb' hz' ⊢
  change (2 : ZMod m) ^ v = 2 ^ (v % period) * (1 + (c : ZMod m) * ↑(v / period))
  conv_lhs => rw [← Nat.mod_add_div v period]
  rw [pow_add, pow_mul]
  congr 1
  generalize v / period = q
  rw [hb']
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (q : ZMod m) * hz'

private theorem two_pow_65537_square (v : ℕ) :
    2 ^ v ≡ 2 ^ (v % 32) * (1 + 4294967295 * (v / 32)) [MOD 4295098369] :=
  two_pow_linear_mod v (by decide : 2 ^ 32 ≡ 1 + 4294967295 [MOD 4295098369]) (by decide)

private def blockLengthPass65537 (j v b : ℕ) : Prop :=
  let r := (8 * j * 2 ^ (v % 32) * (1 + 4294967295 * (v / 32)) + (3 - b)) % 4295098369
  (r - r / 65537) % 65537 ≤ 2

private instance (j v b : ℕ) : Decidable (blockLengthPass65537 j v b) := by
  unfold blockLengthPass65537
  infer_instance

private theorem block_mod_65537 {j n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2) :
    blockLengthPass65537 j v (k % 2) := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp : Nat.Prime 65537 := by norm_num
  have hcount := prime_suffix_count_mod_le_two hp hn hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hsum : N - k = 8 * j * 2 ^ v + (3 - k % 2) := by omega
  have hmod := ((two_pow_65537_square v).mul_left (8 * j)).add_right (3 - k % 2)
  change (8 * j * 2 ^ v + (3 - k % 2)) % (65537 * 65537) =
    (8 * j * (2 ^ (v % 32) * (1 + 4294967295 * (v / 32))) + (3 - k % 2)) %
      (65537 * 65537) at hmod
  rw [hsum, hmod, ← mul_assoc] at hcount
  exact hcount

private def blockEarlyResidues (j limit : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (blockJointResidues j ×ˢ range ((limit + 69903) / 69904)).filter fun ((a, q), t) =>
    let v := a + 4112 * q + 69904 * t
    v < limit ∧ ∃ b : Fin 2, blockLengthPass j 257 a b.val ∧
      blockLengthPass j 17 (v % 136) b.val ∧ blockLengthPass65537 j v b.val ∧
        (8 * j * 2 ^ (v % 20) + (3 - b.val)) % 25 ∉
          ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem seven_early_residues_empty : blockEarlyResidues 1 1056773 = ∅ := by decide

set_option maxRecDepth 10000 in
private theorem block_early_residue {j limit n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hlt : v < limit) : ((v % 4112, v % 69904 / 4112), v / 69904) ∈ blockEarlyResidues j limit := by
  have h257 : blockLengthPass j 257 (v % 4112) (k % 2) :=
    block_prime_test hn hN hk hs hlen (by decide : Nat.Prime 257)
      ((by decide : 256 ∣ 65536).trans hd)
      (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])
  have h17 : blockLengthPass j 17 (v % 136) (k % 2) :=
    block_prime_test hn hN hk hs hlen (by decide : Nat.Prime 17)
      ((by decide : 16 ∣ 65536).trans hd)
      (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])
  have hj : (v % 4112, v % 69904 / 4112) ∈ blockJointResidues j :=
    block_joint_residue h257 h17
  have h65537 := block_mod_65537 hn hd hN hk hs hlen
  have h4 : 4 ∣ n := (by decide : 4 ∣ 65536).trans hd
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have h5 := suffix_length_exclusions_mod_twenty_five hn h4
    (by omega) (by omega) hs
  rw [block_length_mod hlen (by decide : 2 ^ 20 ≡ 1 [MOD 25])] at h5
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  have hvdecomp : v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) = v := by
    omega
  simp only [blockEarlyResidues, mem_filter, mem_product, mem_range, hvdecomp]
  exact ⟨⟨hj, by omega⟩, hlt, ⟨b, h257, h17, h65537, h5⟩⟩

set_option maxRecDepth 10000 in
private theorem block_valuation_lower {j limit n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hempty : blockEarlyResidues j limit = ∅) : limit ≤ v := by
  by_contra! hlt
  have hm := block_early_residue hn hd hN hk hs hlen hlt
  rw [hempty] at hm
  exact notMem_empty _ hm

private theorem one_block_valuation_lower {n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v + 3 - k % 2) : 1056773 ≤ v :=
  block_valuation_lower (j := 1) hn hd hN hk hs (by simpa only [mul_one] using hlen)
    seven_early_residues_empty

/-- Four prime-square tests give a valuation lower bound above one million. -/
theorem seven_times_two_pow_valuation_lower_65537 {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) : 1056773 ≤ v := by
  have hv16 : 16 ≤ v := by
    have := seven_times_two_pow_valuation_lower hv hN hk hs
    omega
  exact one_block_valuation_lower (by positivity)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 7) hN hk hs
    (seven_times_two_pow_length hv hN hk hs)

/-- For odd part nine, valuation at least two still forces exactly one
dyadic block of odd bases. -/
theorem nine_times_two_pow_length {v N k : ℕ} (hv : 2 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) :
    N - k = 8 * 2 ^ v + 3 - k % 2 := by
  have hpow : 4 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hn : 3 < 9 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (9 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 9)]
  exact one_dyadic_block_length hn hN hk hs hval (by omega)

private theorem no_exponent_eighteen_in_window :
    ∀ (N k : Fin 40), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 18) ≠ N.val ^ 18 := by
  decide +kernel

/-- The two primes 7 and 19 rule out every small valuation for odd part nine. -/
theorem nine_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) : 29 ≤ v := by
  by_contra! hlt
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hd : 18 ∣ 9 * 2 ^ v := by
      have h := pow_dvd_pow 2 (show 1 ≤ v by omega)
      exact Nat.mul_dvd_mul_left 9 h
    have h7 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 7) (by positivity)
      ((by decide : 6 ∣ 18).trans hd) (by omega) (by omega) hs
    have h19 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 19) (by positivity)
      hd (by omega) (by omega) hs
    rw [prefix_count_mod_square (by decide : 0 < 7)] at h7
    rw [prefix_count_mod_square (by decide : 0 < 19)] at h19
    have hlen := nine_times_two_pow_length hv2 hN hk hs
    have hsum : N - k = 8 * 2 ^ v + (3 - k % 2) := by omega
    rw [hsum] at h7 h19
    have htable : ∀ a : Fin 29, ∀ b : Fin 2, 2 ≤ a.val →
        ¬ (oneBlockLengthPass 7 a.val b.val ∧ oneBlockLengthPass 19 a.val b.val) := by decide
    exact htable ⟨v, hlt⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv2 ⟨h7, h19⟩
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact no_exponent_eighteen_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs

private def nineSmallPrimeTests (v b : ℕ) : Prop :=
  oneBlockLengthPass 7 (v % 21) b ∧ oneBlockLengthPass 19 (v % 342) b ∧
    oneBlockLengthPass 73 (v % 657) b

private instance (v b : ℕ) : Decidable (nineSmallPrimeTests v b) := by
  unfold nineSmallPrimeTests
  infer_instance

private def nineEarlyResidues : Finset (ℕ × ℕ) :=
    sevenJointResidues.filter (fun (a, q) =>
      let v := a + 4112 * q
      v < 12202 ∧ ∃ b : Fin 2, oneBlockLengthPass 257 a b.val ∧
        oneBlockLengthPass 17 (v % 136) b.val ∧ nineSmallPrimeTests v b.val)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem nine_early_residues_empty : nineEarlyResidues = ∅ := by decide

set_option maxRecDepth 10000 in
private theorem nine_block_prime_tests {v N k : ℕ} (hv29 : 29 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) :
    oneBlockLengthPass 17 (v % 136) (k % 2) ∧
      oneBlockLengthPass 257 (v % 4112) (k % 2) ∧ nineSmallPrimeTests v (k % 2) := by
  have hlen := nine_times_two_pow_length (by omega) hN hk hs
  have hn : 0 < 9 * 2 ^ v := by positivity
  have test {p period : ℕ} (hp : p.Prime) (hd : p - 1 ∣ 9 * 2 ^ v)
      (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
      oneBlockLengthPass p (v % period) (k % 2) :=
    one_block_prime_test hn hN hk hs hlen hp hd hperiod
  have h18 : 18 ∣ 9 * 2 ^ v := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 (by omega : 1 ≤ v))
  have h7 := test (by decide : Nat.Prime 7) ((by decide : 6 ∣ 18).trans h18)
    (by decide : 2 ^ 21 ≡ 1 [MOD 7 * 7])
  have h19 := test (by decide : Nat.Prime 19) h18
    (by decide : 2 ^ 342 ≡ 1 [MOD 19 * 19])
  have h73 := test (by decide : Nat.Prime 73)
    (Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 (by omega : 3 ≤ v)))
    (by decide : 2 ^ 657 ≡ 1 [MOD 73 * 73])
  have h17 := test (by decide : Nat.Prime 17)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 4 ≤ v)) 9)
    (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])
  have h257 := test (by decide : Nat.Prime 257)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 8 ≤ v)) 9)
    (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])
  exact ⟨h17, h257, h7, h19, h73⟩

set_option maxRecDepth 10000 in
/-- Five prime-square tests rule out odd part nine below valuation 12,202. -/
theorem nine_times_two_pow_valuation_lower_prime_squares {v N k : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) : 12202 ≤ v := by
  by_contra! hlt
  have hv29 := nine_times_two_pow_valuation_lower hv hN hk hs
  obtain ⟨h17, h257, hsmall⟩ := nine_block_prime_tests hv29 hN hk hs
  have hj : (v % 4112, v / 4112) ∈ sevenJointResidues := by
    have := one_block_joint_residue h257 h17
    simpa only [Nat.mod_eq_of_lt (by omega : v < 69904)] using this
  have hm : (v % 4112, v / 4112) ∈ nineEarlyResidues := by
    simp only [nineEarlyResidues, mem_filter, Nat.mod_add_div]
    exact ⟨hj, hlt, ⟨⟨k % 2, Nat.mod_lt _ (by decide)⟩, h257, h17, hsmall⟩⟩
  rw [nine_early_residues_empty] at hm
  exact notMem_empty _ hm

private def nineLengthPass577 (v b : ℕ) : Prop :=
  let r := (8 * 2 ^ (v % 144) * (1 + 65201 * (v / 144)) + (3 - b)) % 332929
  (r - r / 577) % 577 ≤ 2

private instance (v b : ℕ) : Decidable (nineLengthPass577 v b) := by
  unfold nineLengthPass577
  infer_instance

private theorem nine_times_two_pow_mod_577 {v N k : ℕ} (hv : 6 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) :
    nineLengthPass577 v (k % 2) := by
  have hd : 577 - 1 ∣ 9 * 2 ^ v := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 hv)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp : Nat.Prime 577 := by norm_num
  have hcount := prime_suffix_count_mod_le_two hp (by positivity) hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hlen := nine_times_two_pow_length (by omega) hN hk hs
  have hsum : N - k = 8 * 2 ^ v + (3 - k % 2) := by omega
  have hpow := two_pow_linear_mod v (by decide : 2 ^ 144 ≡ 1 + 65201 [MOD 332929])
    (by decide)
  have hmod := (hpow.mul_left 8).add_right (3 - k % 2)
  change (8 * 2 ^ v + (3 - k % 2)) % (577 * 577) =
    (8 * (2 ^ (v % 144) * (1 + 65201 * (v / 144))) + (3 - k % 2)) % (577 * 577) at hmod
  rw [hsum, hmod, ← mul_assoc] at hcount
  exact hcount

private def jointParityResidues : Finset ((ℕ × ℕ) × Fin 2) :=
  (sevenJointResidues ×ˢ univ).filter fun ((a, q), b) =>
    oneBlockLengthPass 257 a b.val ∧ oneBlockLengthPass 17 ((a + 4112 * q) % 136) b.val

private def nineEarlyResidues577 : Finset ((ℕ × ℕ) × Fin 2) :=
  jointParityResidues.filter fun ((a, q), b) =>
    ∃ t : Fin 59,
      let v := a + 4112 * q + 69904 * t.val
      v < 4103257 ∧ nineSmallPrimeTests v b.val ∧ nineLengthPass577 v b.val

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem nine_early_residues_577_empty : nineEarlyResidues577 = ∅ := by decide +kernel

set_option maxRecDepth 10000 in
/-- The extra prime 577 raises the valuation lower bound above four million. -/
theorem nine_times_two_pow_valuation_lower_577 {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) : 4103257 ≤ v := by
  by_contra! hlt
  have hv29 := nine_times_two_pow_valuation_lower hv hN hk hs
  obtain ⟨h17, h257, hsmall⟩ := nine_block_prime_tests hv29 hN hk hs
  have hj : (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues :=
    one_block_joint_residue h257 h17
  have h577 := nine_times_two_pow_mod_577 (by omega) hN hk hs
  have hvdecomp : v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) = v := by
    omega
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  let t : Fin 59 := ⟨v / 69904, by omega⟩
  have hv17 : (v % 4112 + 4112 * (v % 69904 / 4112)) % 136 = v % 136 := by omega
  have hp : ((v % 4112, v % 69904 / 4112), b) ∈ jointParityResidues := by
    simp only [jointParityResidues, mem_filter, mem_product, mem_univ, and_true, hv17]
    exact ⟨hj, h257, h17⟩
  have hm : ((v % 4112, v % 69904 / 4112), b) ∈ nineEarlyResidues577 := by
    apply mem_filter.mpr
    refine ⟨hp, t, ?_⟩
    change v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) < 4103257 ∧ _
    rw [hvdecomp]
    exact ⟨hlt, hsmall, h577⟩
  rw [nine_early_residues_577_empty] at hm
  exact notMem_empty _ hm

/-- Prime 23 handles the small valuations for odd part eleven. For
larger valuations the endpoint bound forces one dyadic block and the
same four-prime certificate as for odd part seven applies. -/
theorem eleven_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (11 * 2 ^ v)) = N ^ (11 * 2 ^ v)) : 1056773 ≤ v := by
  have hpow : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
  have hn : 3 < 11 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (11 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 11)]
  by_cases hv16 : 16 ≤ v
  · have hbig : 128 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ v by omega)
    exact one_block_valuation_lower (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 11) hN hk hs
      (one_dyadic_block_length hn hN hk hs hval (by omega))
  exfalso
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hu := (witness_endpoint_window hn hN hk hs).2
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hj2 : j ≤ 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (8 * 2 ^ v) (show 3 ≤ j by omega)
    rw [show (8 * 2 ^ v) * 3 = 24 * 2 ^ v by ring] at hmul
    omega
  have hd : 23 - 1 ∣ 11 * 2 ^ v :=
    Nat.mul_dvd_mul_left 11 (pow_dvd_pow 2 (show 1 ≤ v by omega))
  have h23 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 23) (by positivity)
    hd (by omega) (by omega) hs
  rw [hlen] at h23
  have htable : ∀ a : Fin 16, ∀ b : Fin 3, ∀ c : Fin 2, 0 < a.val → 0 < b.val →
      let L := 8 * 2 ^ a.val * b.val + 3 - c.val
      2 < (L - L / 23) % 23 := by decide
  exact (not_lt_of_ge h23) (htable ⟨v, by omega⟩ ⟨j, by omega⟩
    ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv hj)

private theorem witness_exponent_decomposition {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    Even n ∧ 0 < padicValNat 2 n ∧ Odd (ordCompl[2] n) ∧
      n = (ordCompl[2] n) * 2 ^ padicValNat 2 n := by
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  have he := exponent_even hn hN hk hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : 0 < v := one_le_padicValNat_of_dvd (by omega : n ≠ 0) he.two_dvd
  have hodd : Odd d := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega : n ≠ 0) h.two_dvd)
  have heq : n = d * 2 ^ v := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self n 2
    change 2 ^ n.factorization 2 * d = n at hh
    rw [n.factorization_def Nat.prime_two, mul_comm] at hh
    exact hh.symm
  exact ⟨he, hv, hodd, heq⟩

/-- Every witness has odd part at least thirteen or valuation at
least 1,056,773. -/
theorem witness_odd_part_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    13 ≤ ordCompl[2] n ∨ 1056773 ≤ padicValNat 2 n := by
  obtain ⟨he, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  change n = d * 2 ^ v at heq
  have hgt : 3 < d := by
    have hb := even_exponent_bound
      (by omega : 4 ≤ n) he hN hk (witness_last_pair hN hk hs) hs
    change 3 * 2 ^ v < n at hb
    rw [heq] at hb
    by_contra! h
    exact (not_le_of_gt hb) (Nat.mul_le_mul_right _ h)
  change 13 ≤ d ∨ 1056773 ≤ v
  by_cases hd : 13 ≤ d
  · exact Or.inl hd
  right
  have hcases : d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by
    have := Nat.odd_iff.mp hodd
    omega
  rw [heq] at hs
  rcases hcases with h | h | h | h <;> rw [h] at hs
  · exact (no_exponent_five_times_two_pow hv hN hk hs).elim
  · exact seven_times_two_pow_valuation_lower_65537 hv hN hk hs
  · have := nine_times_two_pow_valuation_lower_577 hv hN hk hs
    omega
  · exact eleven_times_two_pow_valuation_lower hv hN hk hs

private theorem two_dyadic_block_valuation_lower {n v j N k : ℕ}
    (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hj : 0 < j) (hj2 : j ≤ 2) : 1056772 ≤ v := by
  rcases (show j = 1 ∨ j = 2 by omega) with h | h
  · rw [h, mul_one] at hlen
    have := one_block_valuation_lower hn hd hN hk hs hlen
    omega
  · rw [h, show 8 * 2 ^ v * 2 = 8 * 2 ^ (v + 1) by rw [pow_succ]; ring] at hlen
    have := one_block_valuation_lower hn hd hN hk hs hlen
    omega

private theorem dyadic_block_count_le {n v j N k b : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hcap : 10000 * n + 97034 ≤ 6931 * (8 * 2 ^ v * (b + 1) + 3)) : j ≤ b := by
  have hu := (witness_endpoint_window hn hN hk hs).2
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_contra! h
  have hmul := Nat.mul_le_mul_left (8 * 2 ^ v) (show b + 1 ≤ j by omega)
  omega

private theorem no_exponent_twenty_six_in_window :
    ∀ (N k : Fin 52), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 26) ≠ N.val ^ 26 := by
  decide +kernel

/-- For odd part thirteen, both possible dyadic block counts lead to
the same residue certificate with an offset of at most one in the valuation. -/
theorem thirteen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (13 * 2 ^ v)) = N ^ (13 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hpow : 4 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hn : 3 < 13 * 2 ^ v := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValNat 2 (13 * 2 ^ v) = v := by
      rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
      simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 13)]
    obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
    rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
    have hj2 : j ≤ 2 := dyadic_block_count_le hn hN hk hs hlen (by omega)
    by_cases hv16 : 16 ≤ v
    · have hd : 65536 ∣ 13 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 13
      exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj hj2
    exfalso
    have h53 : 53 - 1 ∣ 13 * 2 ^ v := Nat.mul_dvd_mul_left 13 (pow_dvd_pow 2 hv2)
    have hcount53 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 53)
      (by positivity) h53 (by omega) (by omega) hs
    have hcount17 (hv4 : 4 ≤ v) :
        ((N - k) - (N - k) / 17) % 17 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 17) (by positivity)
        (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv4) 13) (by omega) (by omega) hs
    rw [hlen] at hcount53 hcount17
    have htable : ∀ a : Fin 16, ∀ b : Fin 3, ∀ c : Fin 2, 2 ≤ a.val → 0 < b.val →
        let L := 8 * 2 ^ a.val * b.val + 3 - c.val
        (L - L / 53) % 53 ≤ 2 → (4 ≤ a.val → (L - L / 17) % 17 ≤ 2) → False := by decide
    exact htable ⟨v, by omega⟩ ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩
      hv2 hj hcount53 hcount17
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact (no_exponent_twenty_six_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs).elim

/-- Below valuation 1,056,772, the odd part of every witness is at least fifteen. -/
theorem witness_odd_part_fifteen_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    15 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 15 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 13 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (thirteen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr (by omega)

/-- Prime-square tests for 5, 11 and 31 handle the small valuations for
odd part fifteen. At large valuations only one or two blocks can fit. -/
theorem fifteen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (15 * 2 ^ v)) = N ^ (15 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hpow : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
  have hn : 3 < 15 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (15 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 15)]
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj3 : j ≤ 3 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  have hj2 (hv3 : 3 ≤ v) : j ≤ 2 := by
    have hpow8 : 8 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv3
    exact dyadic_block_count_le hn hN hk hs hlen (by omega)
  by_cases hv16 : 16 ≤ v
  · have hd : 65536 ∣ 15 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 15
    exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj (hj2 (by omega))
  exfalso
  have hd : 30 ∣ 15 * 2 ^ v := Nat.mul_dvd_mul_left 15 (pow_dvd_pow 2 (show 1 ≤ v by omega))
  have hcount31 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 31)
    (by positivity) hd (by omega) (by omega) hs
  have hcount11 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 11)
    (by positivity) ((by decide : 10 ∣ 30).trans hd) (by omega) (by omega) hs
  have hcount5 (hv2 : 2 ≤ v) : ((N - k) - (N - k) / 5) % 5 ≤ 2 :=
    prime_suffix_count_mod_le_two (by decide : Nat.Prime 5) (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 15) (by omega) (by omega) hs
  rw [hlen] at hcount31 hcount11 hcount5
  have htable : ∀ a : Fin 16, ∀ b : Fin 4, ∀ c : Fin 2, 0 < a.val → 0 < b.val →
      (3 ≤ a.val → b.val ≤ 2) →
      let L := 8 * 2 ^ a.val * b.val + 3 - c.val
      (L - L / 31) % 31 ≤ 2 → (L - L / 11) % 11 ≤ 2 →
        (2 ≤ a.val → (L - L / 5) % 5 ≤ 2) → False := by decide
  exact htable ⟨v, by omega⟩ ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩
    hv hj hj2 hcount31 hcount11 hcount5

/-- Below valuation 1,056,772, the odd part of every witness is at least seventeen. -/
theorem witness_odd_part_seventeen_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    17 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_fifteen_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 17 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 15 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (fifteen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr hval

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem three_block_early_residues_empty : blockEarlyResidues 3 1056773 = ∅ := by decide +kernel

private theorem no_exponent_thirty_four_in_window :
    ∀ (N k : Fin 64), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 34) ≠ N.val ^ 34 := by
  decide +kernel

private theorem no_exponent_sixty_eight_length_ninety_nine :
    ∀ N : Fin 113, 100 ≤ N.val → (∑ i ∈ Ico (N.val - 99) N.val, i ^ 68) ≠ N.val ^ 68 := by
  decide +kernel

/-- Odd part seventeen permits up to three dyadic blocks. Separate
prime-square certificates cover the one-or-two and three-block cases. -/
theorem seventeen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (17 * 2 ^ v)) = N ^ (17 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hpow : 4 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hn : 3 < 17 * 2 ^ v := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValNat 2 (17 * 2 ^ v) = v := by
      rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
      simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 17)]
    obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
    rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
    have hj3 : j ≤ 3 := dyadic_block_count_le hn hN hk hs hlen (by omega)
    by_cases hv16 : 16 ≤ v
    · have hd : 65536 ∣ 17 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 17
      by_cases hj2 : j ≤ 2
      · exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj hj2
      · have h3 : j = 3 := by omega
        have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
          rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
        have := block_valuation_lower (by positivity) hd hN hk hs hlength
          three_block_early_residues_empty
        omega
    exfalso
    have hcount5 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 5) (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 17) (by omega) (by omega) hs
    have hcount17 (hv4 : 4 ≤ v) : ((N - k) - (N - k) / 17) % 17 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 17) (by positivity)
        (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv4) 17) (by omega) (by omega) hs
    have hcount137 (hv3 : 3 ≤ v) : ((N - k) - (N - k) / 137) % 137 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 137) (by positivity)
        (Nat.mul_dvd_mul_left 17 (pow_dvd_pow 2 hv3)) (by omega) (by omega) hs
    have heven : Even (17 * 2 ^ v) :=
      (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 17
    have h9 := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
    rw [hlen] at hcount5 hcount17 hcount137 h9
    have htable : ∀ a : Fin 16, ∀ b : Fin 4, ∀ c : Fin 2, 2 ≤ a.val → 0 < b.val →
        let L := 8 * 2 ^ a.val * b.val + 3 - c.val
        (L - L / 5) % 5 ≤ 2 → (4 ≤ a.val → (L - L / 17) % 17 ≤ 2) →
        (3 ≤ a.val → (L - L / 137) % 137 ≤ 2) →
        (L % 9 ≠ 3 ∧ L % 9 ≠ 5) → a.val = 2 ∧ L = 99 := by decide
    obtain ⟨hv_eq, h99⟩ := htable ⟨v, by omega⟩ ⟨j, by omega⟩
      ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv2 hj hcount5 hcount17 hcount137 h9
    change v = 2 at hv_eq
    change 8 * 2 ^ v * j + 3 - k % 2 = 99 at h99
    have hu := (witness_endpoint_window hn hN hk hs).2
    rw [hv_eq] at hs hu
    norm_num at hs hu
    have hstart : N - 99 = k := by omega
    have hN100 : 100 ≤ N := by omega
    exact no_exponent_sixty_eight_length_ninety_nine ⟨N, by omega⟩ hN100
      (by change (∑ i ∈ Ico (N - 99) N, i ^ 68) = N ^ 68; rwa [hstart])
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact (no_exponent_thirty_four_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs).elim

/-- Below valuation 1,056,772, the odd part of every witness is at least nineteen. -/
theorem witness_odd_part_nineteen_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    19 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_seventeen_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 19 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 17 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (seventeen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr hval

private theorem no_exponent_thirty_eight_in_window :
    ∀ (N k : Fin 69), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 38) ≠ N.val ^ 38 := by
  decide +kernel

private theorem no_exponent_seventy_six_length_ninety_nine :
    ∀ x : Fin 24, (∑ i ∈ Ico (x.val + 1) (x.val + 100), i ^ 76) ≠ (x.val + 100) ^ 76 := by
  decide +kernel

private theorem no_exponent_152_length_195 :
    ∀ x : Fin 38, (∑ i ∈ Ico (x.val + 1) (x.val + 196), i ^ 152) ≠ (x.val + 196) ^ 152 := by
  decide +kernel

/-- The three-block certificate also applies to odd part nineteen. -/
theorem nineteen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (19 * 2 ^ v)) = N ^ (19 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hpow : 4 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hn : 3 < 19 * 2 ^ v := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValNat 2 (19 * 2 ^ v) = v := by
      rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
      simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 19)]
    obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
    rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
    have hj3 : j ≤ 3 := dyadic_block_count_le hn hN hk hs hlen (by omega)
    by_cases hv16 : 16 ≤ v
    · have hd : 65536 ∣ 19 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 19
      by_cases hj2 : j ≤ 2
      · exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj hj2
      · have h3 : j = 3 := by omega
        have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
          rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
        have := block_valuation_lower (by positivity) hd hN hk hs hlength
          three_block_early_residues_empty
        omega
    exfalso
    have hcount5 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 5) (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 19) (by omega) (by omega) hs
    have hcount17 (hv4 : 4 ≤ v) : ((N - k) - (N - k) / 17) % 17 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 17) (by positivity)
        (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv4) 19) (by omega) (by omega) hs
    have heven : Even (19 * 2 ^ v) :=
      (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 19
    have h9 := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
    rw [hlen] at hcount5 hcount17 h9
    have htable : ∀ a : Fin 16, ∀ b : Fin 4, ∀ c : Fin 2, 2 ≤ a.val → 0 < b.val →
        let L := 8 * 2 ^ a.val * b.val + 3 - c.val
        (L - L / 5) % 5 ≤ 2 → (4 ≤ a.val → (L - L / 17) % 17 ≤ 2) →
        (L % 9 ≠ 3 ∧ L % 9 ≠ 5) → (a.val = 2 ∧ L = 99) ∨ (a.val = 3 ∧ L = 195) := by decide
    have hc := htable ⟨v, by omega⟩ ⟨j, by omega⟩
      ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv2 hj hcount5 hcount17 h9
    have hu := (witness_endpoint_window hn hN hk hs).2
    rcases hc with ⟨hv_eq, h99⟩ | ⟨hv_eq, h195⟩
    · change v = 2 at hv_eq
      change 8 * 2 ^ v * j + 3 - k % 2 = 99 at h99
      rw [hv_eq] at hs hu
      norm_num at hs hu
      exact no_exponent_seventy_six_length_ninety_nine ⟨N - 100, by omega⟩ (by
        change (∑ i ∈ Ico (N - 100 + 1) (N - 100 + 100), i ^ 76) = (N - 100 + 100) ^ 76
        simpa only [show N - 100 + 1 = k by omega, show N - 100 + 100 = N by omega] using hs)
    · change v = 3 at hv_eq
      change 8 * 2 ^ v * j + 3 - k % 2 = 195 at h195
      rw [hv_eq] at hs hu
      norm_num at hs hu
      exact no_exponent_152_length_195 ⟨N - 196, by omega⟩ (by
        change (∑ i ∈ Ico (N - 196 + 1) (N - 196 + 196), i ^ 152) = (N - 196 + 196) ^ 152
        simpa only [show N - 196 + 1 = k by omega, show N - 196 + 196 = N by omega] using hs)
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact (no_exponent_thirty_eight_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs).elim

/-- Below valuation 1,056,772, the odd part of every witness is at least twenty-one. -/
theorem witness_odd_part_twenty_one_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    21 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_nineteen_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 21 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 19 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (nineteen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr hval

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem five_block_early_residues_empty : blockEarlyResidues 5 1056773 = ∅ := by decide +kernel

/-- Throughout the intermediate valuation range, any witness must have
odd part at least thirty-five. -/
theorem witness_odd_part_at_least_thirty_five {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 1056771) :
    35 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 1056771 at hvupper
  change 35 ≤ d
  by_contra! hsmall
  have hd33 : d ≤ 33 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 33 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd33
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 128 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj5 : j ≤ 5 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  by_cases hj2 : j ≤ 2
  · have := two_dyadic_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj2
    omega
  rcases (show j = 3 ∨ j = 4 ∨ j = 5 by omega) with h3 | h4 | h5
  · have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
    have := block_valuation_lower (by omega) hdiv hN hk hs hlength
      three_block_early_residues_empty
    omega
  · rw [h4, show 8 * 2 ^ v * 4 = 8 * 2 ^ (v + 2) by rw [pow_add]; ring] at hlen
    have := one_block_valuation_lower (by omega) hdiv hN hk hs hlen
    omega

  · have hlength : N - k = 8 * 5 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h5, show 8 * 2 ^ v * 5 = 8 * 5 * 2 ^ v by ring]
    have := block_valuation_lower (by omega) hdiv hN hk hs hlength
      five_block_early_residues_empty
    omega

/-- Throughout the intermediate valuation range, any witness must have
odd part at least twenty-nine. -/
theorem witness_odd_part_at_least_twenty_nine {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 1056771) :
    29 ≤ ordCompl[2] n := by
  have := witness_odd_part_at_least_thirty_five hn hN hk hs hv16 hvupper
  omega

private def smallLengthPrimes : Fin 8 → ℕ := ![5, 7, 11, 17, 19, 43, 47, 101]

private theorem small_length_prime (i : Fin 8) : (smallLengthPrimes i).Prime := by
  fin_cases i <;> norm_num [smallLengthPrimes]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem small_odd_part_length_table :
    ∀ (d : Fin 4) (v : Fin 16) (j : Fin 6) (b : Fin 2), 0 < v.val → 0 < j.val →
      let n := (21 + 2 * d.val) * 2 ^ v.val
      let L := 8 * 2 ^ v.val * j.val + 3 - b.val
      6931 * (L + 1) < 10000 * n + 97034 →
      (L % 9 ≠ 3 ∧ L % 9 ≠ 5) →
      (∀ i : Fin 8, smallLengthPrimes i - 1 ∣ n →
        (L - L / smallLengthPrimes i) % smallLengthPrimes i ≤ 2) →
      n = 54 ∧ L = 82 := by
  decide +kernel

private theorem no_exponent_fifty_four_length_eighty_two :
    ∀ x : Fin 9, (∑ i ∈ Ico (x.val + 1) (x.val + 83), i ^ 54) ≠ (x.val + 83) ^ 54 := by
  decide +kernel

/-- All valuations below 1,056,771 require odd part at least twenty-nine. -/
theorem witness_odd_part_twenty_nine_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    29 ≤ ordCompl[2] n ∨ 1056771 ≤ padicValNat 2 n := by
  by_cases hvupper : 1056771 ≤ padicValNat 2 n
  · exact Or.inr hvupper
  left
  by_cases hv16 : 16 ≤ padicValNat 2 n
  · exact witness_odd_part_at_least_twenty_nine hn hN hk hs hv16 (by omega)
  by_contra! hsmall
  obtain ⟨he, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  have hd21 : 21 ≤ ordCompl[2] n :=
    (witness_odd_part_twenty_one_or_large_valuation hn hN hk hs).resolve_right (by omega)
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  change n = d * 2 ^ v at heq
  have hoffset : d = 21 + 2 * ((d - 21) / 2) := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    change 21 ≤ d at hd21
    omega
  have hdfin : (d - 21) / 2 < 4 := by
    change d < 29 at hsmall
    omega
  have hvfin : v < 16 := by
    change ¬16 ≤ v at hv16
    omega
  have hp : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v from hv)
  have hnupper : n ≤ 27 * 2 ^ v := by
    rw [heq]
    change Odd d at hodd
    change d < 29 at hsmall
    have := Nat.odd_iff.mp hodd
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj5 : j ≤ 5 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hcap : 6931 * ((N - k) + 1) < 10000 * n + 97034 := by omega
  have h9 := suffix_length_not_three_or_five (by omega) he (by omega) (by omega) hs
  have htests (i : Fin 8) (hi : smallLengthPrimes i - 1 ∣ n) :
      ((N - k) - (N - k) / smallLengthPrimes i) % smallLengthPrimes i ≤ 2 :=
    prime_suffix_count_mod_le_two (small_length_prime i) (by omega) hi (by omega) (by omega) hs
  have hn' : n = (21 + 2 * ((d - 21) / 2)) * 2 ^ v :=
    heq.trans (congrArg (· * 2 ^ v) hoffset)
  rw [hlen] at hcap h9
  have htn : 6931 * (8 * 2 ^ v * j + 3 - k % 2 + 1) <
      10000 * ((21 + 2 * ((d - 21) / 2)) * 2 ^ v) + 97034 := by
    rw [← hn']
    exact hcap
  have hc := small_odd_part_length_table ⟨(d - 21) / 2, hdfin⟩ ⟨v, hvfin⟩
    ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv hj htn h9 (by
      intro i hi
      change smallLengthPrimes i - 1 ∣ (21 + 2 * ((d - 21) / 2)) * 2 ^ v at hi
      rw [← hn'] at hi
      simpa only [hlen] using htests i hi)
  obtain ⟨hn54, hL⟩ := hc
  change (21 + 2 * ((d - 21) / 2)) * 2 ^ v = 54 at hn54
  change 8 * 2 ^ v * j + 3 - k % 2 = 82 at hL
  rw [← hn'] at hn54
  rw [hn54] at hu hs
  exact no_exponent_fifty_four_length_eighty_two ⟨N - 83, by omega⟩ (by
    change (∑ i ∈ Ico (N - 83 + 1) (N - 83 + 83), i ^ 54) = (N - 83 + 83) ^ 54
    simpa only [show N - 83 + 1 = k by omega, show N - 83 + 83 = N by omega] using hs)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem seven_block_early_residues_empty :
    blockEarlyResidues 7 599163 = ∅ := by decide +kernel

private theorem eight_block_valuation_lower {n v j N k : ℕ} (hn : 0 < n) (hdiv : 65536 ∣ n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hj : 0 < j) (hj8 : j ≤ 8) : 599163 ≤ v := by
  by_cases hj2 : j ≤ 2
  · have := two_dyadic_block_valuation_lower hn hdiv hN hk hs hlen hj hj2
    omega
  rcases (show j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    h3 | h4 | h5 | h6 | h7 | h8
  · have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength three_block_early_residues_empty
    omega
  · rw [h4, show 8 * 2 ^ v * 4 = 8 * 2 ^ (v + 2) by rw [pow_add]; ring] at hlen
    have := one_block_valuation_lower hn hdiv hN hk hs hlen
    omega
  · have hlength : N - k = 8 * 5 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h5, show 8 * 2 ^ v * 5 = 8 * 5 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength five_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 3 * 2 ^ (v + 1) + 3 - k % 2 := by
      rw [hlen, h6, show 8 * 2 ^ v * 6 = 8 * 3 * 2 ^ (v + 1) by rw [pow_succ]; ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength three_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 7 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h7, show 8 * 2 ^ v * 7 = 8 * 7 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength seven_block_early_residues_empty
    omega
  · rw [h8, show 8 * 2 ^ v * 8 = 8 * 2 ^ (v + 3) by rw [pow_add]; ring] at hlen
    have := one_block_valuation_lower hn hdiv hN hk hs hlen
    omega

/-- In this valuation range, a witness must have odd part at least fifty-one. -/
theorem witness_odd_part_at_least_fifty_one {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 599163) :
    51 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 599163 at hvupper
  change 51 ≤ d
  by_contra! hsmall
  have hd49 : d ≤ 49 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 49 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd49
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 16 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj8 : j ≤ 8 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  have := eight_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj8
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem nine_block_early_residues_empty :
    blockEarlyResidues 9 599163 = ∅ := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem eleven_block_early_residues_empty :
    blockEarlyResidues 11 599163 = ∅ := by decide +kernel

private theorem twelve_block_valuation_lower {n v j N k : ℕ} (hn : 0 < n) (hdiv : 65536 ∣ n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hj : 0 < j) (hj12 : j ≤ 12) : 599163 ≤ v := by
  by_cases hj8 : j ≤ 8
  · have := eight_block_valuation_lower hn hdiv hN hk hs hlen hj hj8
    omega
  rcases (show j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with h9 | h10 | h11 | h12
  · have hlength : N - k = 8 * 9 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h9, show 8 * 2 ^ v * 9 = 8 * 9 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength nine_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 5 * 2 ^ (v + 1) + 3 - k % 2 := by
      rw [hlen, h10, show 8 * 2 ^ v * 10 = 8 * 5 * 2 ^ (v + 1) by rw [pow_succ]; ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength five_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 11 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h11, show 8 * 2 ^ v * 11 = 8 * 11 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength eleven_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 3 * 2 ^ (v + 2) + 3 - k % 2 := by
      rw [hlen, h12, show 8 * 2 ^ v * 12 = 8 * 3 * 2 ^ (v + 2) by rw [pow_add]; ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength three_block_early_residues_empty
    omega


/-- In this valuation range, a witness must have odd part at least seventy-three. -/
theorem witness_odd_part_at_least_seventy_three {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 599163) :
    73 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 599163 at hvupper
  change 73 ≤ d
  by_contra! hsmall
  have hd71 : d ≤ 71 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 71 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd71
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 16 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj12 : j ≤ 12 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  have := twelve_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj12
  omega

private def mediumLengthPrimes : Fin 5 → ℕ := ![5, 17, 59, 67, 257]

set_option maxRecDepth 10000 in
private theorem medium_length_prime (i : Fin 5) : (mediumLengthPrimes i).Prime := by
  fin_cases i <;> norm_num [mediumLengthPrimes]

private def mediumLengthCases (n L : ℕ) : Prop :=
  (n = 62 ∧ L ∈ ({18, 19, 34, 35, 51, 67, 82, 83, 98, 99} : Finset ℕ)) ∨
    (n = 124 ∧ L ∈ ({99, 162, 163} : Finset ℕ)) ∨
    (n = 248 ∧ L ∈ ({195, 258} : Finset ℕ)) ∨ (n = 992 ∧ L = 1282)

private instance (n L : ℕ) : Decidable (mediumLengthCases n L) := by
  unfold mediumLengthCases
  infer_instance

private def mediumLengthTests (n L : ℕ) : Prop :=
  ∀ i : Fin 5, mediumLengthPrimes i - 1 ∣ n →
    (L - L / mediumLengthPrimes i) % mediumLengthPrimes i ≤ 2

private instance (n L : ℕ) : Decidable (mediumLengthTests n L) := by
  unfold mediumLengthTests
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem medium_odd_part_length_table :
    ∀ (d : Fin 3) (v : Fin 16) (j : Fin 7) (b : Fin 2), 0 < v.val → 0 < j.val →
      let n := (29 + 2 * d.val) * 2 ^ v.val
      let L := 8 * 2 ^ v.val * j.val + 3 - b.val
      6931 * (L + 1) < 10000 * n + 97034 →
      (L % 9 ≠ 3 ∧ L % 9 ≠ 5) →
      mediumLengthTests n L →
      mediumLengthCases n L := by
  decide +kernel

/-- At valuation below sixteen, a witness with odd part below thirty-five
must be one of three small exponents and have one of the listed lengths. -/
theorem witness_medium_odd_part_small_valuation_cases {n N k : ℕ}
    (hn : 3 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hsmall : ordCompl[2] n < 35) (hvupper : padicValNat 2 n < 16) :
    (n = 62 ∧ N - k ∈ ({18, 19, 34, 35, 51, 67, 82, 83, 98, 99} : Finset ℕ)) ∨
      (n = 124 ∧ N - k ∈ ({99, 162, 163} : Finset ℕ)) ∨
      (n = 248 ∧ N - k ∈ ({195, 258} : Finset ℕ)) := by
  obtain ⟨he, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  have hd29 : 29 ≤ ordCompl[2] n :=
    (witness_odd_part_twenty_nine_or_large_valuation hn hN hk hs).resolve_right (by omega)
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  change n = d * 2 ^ v at heq
  have hoffset : d = 29 + 2 * ((d - 29) / 2) := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    change 29 ≤ d at hd29
    omega
  have hdfin : (d - 29) / 2 < 3 := by
    change d < 35 at hsmall
    omega
  have hp : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v from hv)
  have hnupper : n ≤ 33 * 2 ^ v := by
    rw [heq]
    change Odd d at hodd
    change d < 35 at hsmall
    have := Nat.odd_iff.mp hodd
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj6 : j ≤ 6 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hcap : 6931 * ((N - k) + 1) < 10000 * n + 97034 := by omega
  have h9 := suffix_length_not_three_or_five (by omega) he (by omega) (by omega) hs
  have htests (i : Fin 5) (hi : mediumLengthPrimes i - 1 ∣ n) :
      ((N - k) - (N - k) / mediumLengthPrimes i) % mediumLengthPrimes i ≤ 2 :=
    prime_suffix_count_mod_le_two (medium_length_prime i) (by omega) hi (by omega) (by omega) hs
  have hn' : n = (29 + 2 * ((d - 29) / 2)) * 2 ^ v :=
    heq.trans (congrArg (· * 2 ^ v) hoffset)
  have hc := medium_odd_part_length_table ⟨(d - 29) / 2, hdfin⟩ ⟨v, hvupper⟩
    ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv hj
    (by simpa only [hn', hlen] using hcap) (by simpa only [hlen] using h9)
    (by
      intro i hi
      change mediumLengthPrimes i - 1 ∣ (29 + 2 * ((d - 29) / 2)) * 2 ^ v at hi
      rw [← hn'] at hi
      simpa only [hlen] using htests i hi)
  change mediumLengthCases ((29 + 2 * ((d - 29) / 2)) * 2 ^ v)
    (8 * 2 ^ v * j + 3 - k % 2) at hc
  rw [← hn', ← hlen] at hc
  unfold mediumLengthCases at hc
  rcases hc with h | h | h | ⟨h992, h1282⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exfalso
  have htest (p : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (hdp : p - 1 ∣ 992) :
      (1282 - 1282 / p) % p = if N % p = 0 then 0 else if N % p ≤ 1282 % p then 2 else 1 := by
    rw [← h1282]
    exact prime_suffix_count_endpoint_mod hprime hp (by omega) (h992.symm ▸ hdp)
      (by omega) (by omega) hs
  have h3 := htest 3 (by decide) (by decide) (by decide)
  have h5 := htest 5 (by decide) (by decide) (by decide)
  have h17 := htest 17 (by decide) (by decide) (by decide)
  have hoddN := Nat.odd_iff.mp (odd_endpoint_of_eq hn hN hk hs)
  rw [h992] at hu
  have h3zero : N % 3 = 0 := by
    by_contra hz
    rw [if_neg hz] at h3
    split at h3 <;> norm_num at h3
  have h17zero : N % 17 = 0 := by
    by_contra hz
    rw [if_neg hz] at h17
    split at h17 <;> norm_num at h17
  have h51 : 51 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3 17) (Nat.dvd_of_mod_eq_zero h3zero) (Nat.dvd_of_mod_eq_zero h17zero)
  have h51zero := Nat.mod_eq_zero_of_dvd h51
  have hN_eq : N = 1377 := by omega
  norm_num [hN_eq] at h5

private def countMatchesEndpoint (p N L : ℕ) : Prop :=
  (L - L / p) % p = if N % p = 0 then 0 else if N % p ≤ L % p then 2 else 1

private instance (p N L : ℕ) : Decidable (countMatchesEndpoint p N L) := by
  unfold countMatchesEndpoint
  infer_instance

private theorem no_medium_window_62 :
    ∀ (N : Fin 104) (x : Fin 10), let L := (![18, 19, 34, 35, 51, 67, 82, 83, 98, 99] : Fin 10 → ℕ) x
      N.val % 2 = 1 → L < N.val → countMatchesEndpoint 3 N.val L →
      (∑ i ∈ Ico (N.val - L) N.val, i ^ 62) ≠ N.val ^ 62 := by decide +kernel

private theorem no_medium_window_124 :
    ∀ (N : Fin 193) (x : Fin 3), let L := (![99, 162, 163] : Fin 3 → ℕ) x
      N.val % 2 = 1 → L < N.val → countMatchesEndpoint 3 N.val L → countMatchesEndpoint 5 N.val L →
      (∑ i ∈ Ico (N.val - L) N.val, i ^ 124) ≠ N.val ^ 124 := by decide +kernel

private theorem no_medium_window_248 :
    ∀ (N : Fin 372) (x : Fin 2), let L := (![195, 258] : Fin 2 → ℕ) x
      N.val % 2 = 1 → L < N.val → countMatchesEndpoint 3 N.val L → countMatchesEndpoint 5 N.val L →
      (∑ i ∈ Ico (N.val - L) N.val, i ^ 248) ≠ N.val ^ 248 := by decide +kernel

/-- At every valuation below 1,056,771, a witness must have odd part at least
thirty-five. -/
theorem witness_odd_part_thirty_five_or_large_valuation {n N k : ℕ}
    (hn : 3 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    35 ≤ ordCompl[2] n ∨ 1056771 ≤ padicValNat 2 n := by
  by_cases hvupper : 1056771 ≤ padicValNat 2 n
  · exact Or.inr hvupper
  left
  by_cases hv16 : 16 ≤ padicValNat 2 n
  · exact witness_odd_part_at_least_thirty_five hn hN hk hs hv16 (by omega)
  by_contra! hsmall
  have hc := witness_medium_odd_part_small_valuation_cases hn hN hk hs hsmall (by omega)
  have he := exponent_even hn hN hk hs
  have ho := Nat.odd_iff.mp (odd_endpoint_of_eq hn hN hk hs)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hL : N - k < N := by omega
  have hstart : N - (N - k) = k := by omega
  have hp3 : countMatchesEndpoint 3 N (N - k) :=
    prime_suffix_count_endpoint_mod (by decide : Nat.Prime 3) (by decide) (by omega)
      he.two_dvd (by omega) (by omega) hs
  have hp5 (hd : 4 ∣ n) : countMatchesEndpoint 5 N (N - k) :=
    prime_suffix_count_endpoint_mod (by decide : Nat.Prime 5) (by decide) (by omega)
      hd (by omega) (by omega) hs
  rcases hc with ⟨h62, hlen⟩ | ⟨h124, hlen⟩ | ⟨h248, hlen⟩
  · rw [h62] at hu hs
    have find : ∀ L ∈ ({18, 19, 34, 35, 51, 67, 82, 83, 98, 99} : Finset ℕ),
        ∃ x : Fin 10, (![18, 19, 34, 35, 51, 67, 82, 83, 98, 99] : Fin 10 → ℕ) x = L := by
      intro L h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := find _ hlen
    exact no_medium_window_62 ⟨N, by omega⟩ x ho (hx.symm ▸ hL) (hx.symm ▸ hp3)
      (by change (∑ i ∈ Ico (N - _) N, i ^ 62) = N ^ 62
          rwa [hx, hstart])
  · have h5 := hp5 (h124.symm ▸ (by decide : 4 ∣ 124))
    rw [h124] at hu hs
    have find : ∀ L ∈ ({99, 162, 163} : Finset ℕ),
        ∃ x : Fin 3, (![99, 162, 163] : Fin 3 → ℕ) x = L := by
      intro L h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := find _ hlen
    exact no_medium_window_124 ⟨N, by omega⟩ x ho (hx.symm ▸ hL) (hx.symm ▸ hp3) (hx.symm ▸ h5)
      (by change (∑ i ∈ Ico (N - _) N, i ^ 124) = N ^ 124
          rwa [hx, hstart])
  · have h5 := hp5 (h248.symm ▸ (by decide : 4 ∣ 248))
    rw [h248] at hu hs
    have find : ∀ L ∈ ({195, 258} : Finset ℕ),
        ∃ x : Fin 2, (![195, 258] : Fin 2 → ℕ) x = L := by
      intro L h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := find _ hlen
    exact no_medium_window_248 ⟨N, by omega⟩ x ho (hx.symm ▸ hL) (hx.symm ▸ hp3) (hx.symm ▸ h5)
      (by change (∑ i ∈ Ico (N - _) N, i ^ 248) = N ^ 248
          rwa [hx, hstart])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem thirteen_block_early_residue :
    blockEarlyResidues 13 599162 = {((2837, 2), 1)} := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem fifteen_block_early_residues_empty :
    blockEarlyResidues 15 599162 = ∅ := by decide +kernel

private def thirteenBlockPrimes : Fin 8 → ℕ := ![4673, 7, 23, 80897, 7, 167, 11, 7]
private def thirteenBlockPowers : Fin 8 → ℕ := ![21590077, 44, 32, 4985615314, 44, 3462, 32, 44]

private theorem thirteen_block_prime (i : Fin 8) : (thirteenBlockPrimes i).Prime := by
  fin_cases i <;> norm_num [thirteenBlockPrimes]

private theorem thirteen_block_power (i : Fin 8) :
    2 ^ 80965 ≡ thirteenBlockPowers i [MOD thirteenBlockPrimes i * thirteenBlockPrimes i] := by
  apply (show ∀ a : Fin 8, 2 ^ 80965 ≡ thirteenBlockPowers a
    [MOD thirteenBlockPrimes a * thirteenBlockPrimes a] by decide +kernel)

private theorem thirteen_block_residue_contradiction {d n N k : ℕ} (hn : 0 < n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hd : Odd d) (hd73 : 73 ≤ d) (hd87 : d ≤ 87) (hn' : n = d * 2 ^ 80965)
    (hlen : N - k = 8 * 13 * 2 ^ 80965 + 3 - k % 2) : False := by
  have hoffset : d = 73 + 2 * ((d - 73) / 2) := by
    have := Nat.odd_iff.mp hd
    omega
  let i : Fin 8 := ⟨(d - 73) / 2, by omega⟩
  let p := thirteenBlockPrimes i
  have hdiv_table : ∀ a : Fin 8, thirteenBlockPrimes a - 1 ∣ (73 + 2 * a.val) * 65536 := by decide
  have hdiv : p - 1 ∣ n := by
    have h := hdiv_table i
    change p - 1 ∣ (73 + 2 * ((d - 73) / 2)) * 65536 at h
    rw [← hoffset] at h
    rw [hn']
    exact h.trans (Nat.mul_dvd_mul_left d (pow_dvd_pow 2 (by decide : 16 ≤ 80965)))
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp := thirteen_block_prime i
  have hcount := prime_suffix_count_mod_le_two hp hn hdiv (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hpow := ((thirteen_block_power i).mul_left (8 * 13)).add_right (3 - k % 2)
  change (8 * 13 * 2 ^ 80965 + (3 - k % 2)) % (p * p) =
    (8 * 13 * thirteenBlockPowers i + (3 - k % 2)) % (p * p) at hpow
  have hlength : N - k = 8 * 13 * 2 ^ 80965 + (3 - k % 2) := by omega
  rw [hlength, hpow] at hcount
  have hcheck : ∀ (a : Fin 8) (b : Fin 2),
      let q := thirteenBlockPrimes a
      let r := (8 * 13 * thirteenBlockPowers a + (3 - b.val)) % (q * q)
      2 < (r - r / q) % q := by decide
  exact (not_lt_of_ge hcount) (hcheck i ⟨k % 2, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 10000 in
/-- The extra primes at the only thirteen-block residue strengthen the
odd-part lower bound throughout this valuation band. -/
theorem witness_odd_part_at_least_eighty_nine {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 599162) :
    89 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 599162 at hvupper
  change 89 ≤ d
  by_contra! hsmall
  have hd87 : d ≤ 87 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 87 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd87
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 16 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj15 : j ≤ 15 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  by_cases hj12 : j ≤ 12
  · have := twelve_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj12
    omega
  rcases (show j = 13 ∨ j = 14 ∨ j = 15 by omega) with h13 | h14 | h15
  · have hlength : N - k = 8 * 13 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h13, show 8 * 2 ^ v * 13 = 8 * 13 * 2 ^ v by ring]
    have hm := block_early_residue (by omega) hdiv hN hk hs hlength hvupper
    rw [thirteen_block_early_residue] at hm
    simp only [mem_singleton, Prod.mk.injEq] at hm
    have hv_eq : v = 80965 := by omega
    have hd73 : 73 ≤ d := by
      by_contra! hlt
      change Odd d at hodd
      have := Nat.odd_iff.mp hodd
      have hncap : n ≤ 71 * 2 ^ v := by
        rw [heq]
        exact Nat.mul_le_mul_right _ (by omega)
      have := dyadic_block_count_le (b := 12) hn hN hk hs hlen (by omega)
      omega
    rw [hv_eq] at heq hlength
    exact thirteen_block_residue_contradiction (by omega) hN hk hs hodd hd73 hd87 heq hlength
  · have hlength : N - k = 8 * 7 * 2 ^ (v + 1) + 3 - k % 2 := by
      rw [hlen, h14, show 8 * 2 ^ v * 14 = 8 * 7 * 2 ^ (v + 1) by rw [pow_succ]; ring]
    have := block_valuation_lower (by omega) hdiv hN hk hs hlength seven_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 15 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h15, show 8 * 2 ^ v * 15 = 8 * 15 * 2 ^ v by ring]
    exact (not_le_of_gt hvupper)
      (block_valuation_lower (by omega) hdiv hN hk hs hlength fifteen_block_early_residues_empty)


/-- Necessary parity, endpoint and odd-part restrictions for the suffix search. -/
def H1 : Prop :=
  ∀ n N k : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N - 2) →
    (∑ i ∈ Ico k N, i ^ n) = N ^ n →
    Even n ∧ 6931 * N < 10000 * n + 97034 ∧
      (35 ≤ ordCompl[2] n ∨ 1056771 ≤ padicValNat 2 n) ∧
      (16 ≤ padicValNat 2 n → padicValNat 2 n < 599162 → 89 ≤ ordCompl[2] n)

theorem restrictions : H1 := by
  intro n N k hn hN hk he
  exact ⟨exponent_even hn hN hk he, (witness_endpoint_window hn hN hk he).2,
    witness_odd_part_thirty_five_or_large_valuation hn hN hk he,
    witness_odd_part_at_least_eighty_nine hn hN hk he⟩

/-- It suffices to find a witness satisfying the stronger restrictions. -/
def H2 : Prop :=
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N - 2) ∧
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n ∧ (∑ i ∈ Ico k N, i ^ n) = N ^ n ∧
    Even n ∧ 6931 * N < 10000 * n + 97034 ∧
    (35 ≤ ordCompl[2] n ∨ 1056771 ≤ padicValNat 2 n) ∧
    (16 ≤ padicValNat 2 n → padicValNat 2 n < 599162 → 89 ≤ ordCompl[2] n)

theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1_H1_R6.H2 := by
  intro hrestrictions hsearch _
  obtain ⟨n, N, k, hn, hN, hk, hp, he, _⟩ := hsearch
  have heven := (hrestrictions n N k hn hN hk he).1
  exact ⟨n, N, k, hn, hN, hk, hp, he, fun hodd => (Nat.not_even_iff_odd.mpr hodd heven).elim⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R6_H2_R1
