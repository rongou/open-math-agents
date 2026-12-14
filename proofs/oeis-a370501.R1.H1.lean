import OMAReductions.R_oeis_a370501_R1

-- Step oeis-a370501.R1.H1 of reduction oeis-a370501.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a370501.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a370501, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a370501).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace A370501

open Finset Filter OMA.S_oeis_a370501

/-- Count multiples of D in (A, A+N] avoiding every prime in P. -/
private noncomputable def cnt (A N D : ℕ) (P : Finset ℕ) : ℝ :=
  ((Ioc A (A+N)).filter fun x ↦ D ∣ x ∧ ∀ p ∈ P, ¬ p ∣ x).card

private noncomputable def dens (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1 / (p : ℝ))

private noncomputable def loss (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 2 / (p : ℝ))

private lemma cnt_empty (A N D : ℕ) (hD : 0 < D) :
    |cnt A N D ∅ - (N : ℝ) / D| ≤ 1 := by
  have he : A / D + ((Ioc A (A+N)).filter (D ∣ ·)).card = (A+N)/D := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div (A+N),
      ← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Ioc_disjoint_Ioc_of_le le_rfl)
  have frac (a : ℕ) : (↑(a / D) : ℝ) ≤ a / (D : ℝ) ∧
      (a : ℝ) / D < ↑(a / D) + 1 := by
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), add_mul, one_mul]
    exact ⟨by exact_mod_cast Nat.div_mul_le_self a D, by exact_mod_cast Nat.lt_div_mul_add hD⟩
  simp only [cnt, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  have hh := frac (A+N)
  rw [Nat.cast_add, add_div, ← he, Nat.cast_add] at hh
  rw [abs_le]
  constructor <;> linarith [frac A]

private lemma cnt_rec (A N D p : ℕ) (P : Finset ℕ) (hc : Nat.Coprime D p) :
    cnt A N D (insert p P) = cnt A N D P - cnt A N (D*p) P := by
  let S := (Ioc A (A+N)).filter fun x ↦ D ∣ x ∧ ∀ q ∈ P, ¬ q ∣ x
  have h₁ : S.filter (p ∣ ·) =
      (Ioc A (A+N)).filter fun x ↦ D * p ∣ x ∧ ∀ q ∈ P, ¬ q ∣ x := by
    ext x
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨hx,hd,hq⟩, hp⟩
      exact ⟨hx,hc.mul_dvd_of_dvd_of_dvd hd hp,hq⟩
    · rintro ⟨hx,h,hq⟩
      exact ⟨⟨hx,(dvd_mul_right D p).trans h,hq⟩,(dvd_mul_left p D).trans h⟩
  have h₂ : S.filter (fun x ↦ ¬ p ∣ x) =
      (Ioc A (A+N)).filter fun x ↦ D ∣ x ∧ ∀ q ∈ insert p P, ¬ q ∣ x := by
    ext x
    simp only [S, mem_filter, forall_mem_insert]
    tauto
  have he := card_filter_add_card_filter_not (s := S) (p ∣ ·)
  rw [h₁, h₂, add_comm] at he
  rw [eq_sub_iff_add_eq]
  unfold cnt
  exact_mod_cast he

private lemma products (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    1 / (P.card + 1 : ℝ) ≤ dens P ∧ dens P ≤ 1 ∧
    1 ≤ loss P ∧ loss P ≤ (P.card + 1 : ℝ)^2 := by
  induction P using Finset.induction_on_max with
  | empty => simp [dens, loss]
  | insert p P hlt ih =>
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q h ↦ hP q (mem_insert_of_mem h)
    have hp := (hP p (mem_insert_self _ _)).two_le
    have hnot : p ∉ P := fun h ↦ (hlt p h).false
    have hsize : P.card + 2 ≤ p := by
      have hs : P ⊆ Icc 2 (p-1) := fun q h ↦ mem_Icc.mpr ⟨(hP' q h).two_le, by
        have := hlt q h
        omega⟩
      have := Finset.card_le_card hs
      rw [Nat.card_Icc] at this
      omega
    obtain ⟨ha,hb,hc,hd⟩ := ih hP'
    have x : 0 < (p : ℝ) := by positivity
    have y : (P.card : ℝ) + 2 ≤ p := by exact_mod_cast hsize
    have f : ((P.card : ℝ)+1) / (P.card+2) ≤ 1 - 1 / (p : ℝ) := by
      field_simp
      linarith
    have g : 1 + 2 / (p : ℝ) ≤ ((P.card : ℝ)+2)^2 / (P.card+1)^2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left y (show 0 ≤ (P.card : ℝ) by positivity)]
    have ff : 0 ≤ 1 - 1 / (p : ℝ) := le_trans (by positivity) f
    have gg : 1 ≤ 1 + 2 / (p : ℝ) := by simp; positivity
    simp only [dens, loss, prod_insert hnot, card_insert_of_notMem hnot, Nat.cast_add,
      Nat.cast_one, add_assoc, one_add_one_eq_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        _ = ((P.card : ℝ)+1)/(P.card+2) * (1/(P.card+1)) := by field_simp
        _ ≤ _ := mul_le_mul f ha (by positivity) ff
    · exact mul_le_one₀ (by simp) (le_trans (by positivity) ha) hb
    · exact one_le_mul_of_one_le_of_one_le gg hc
    · calc
        _ ≤ (((P.card : ℝ)+2)^2 / (P.card+1)^2) * (P.card+1)^2 :=
          mul_le_mul g hd (le_trans zero_le_one hc) (by positivity)
        _ = _ := by field_simp

/-- Stop inclusion-exclusion after h divisibility restrictions. -/
private lemma sieve_error (A N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (h D : ℕ) (hD : 0 < D) (hc : ∀ p ∈ P, Nat.Coprime D p) :
    |cnt A N D P - (N : ℝ) / D * dens P| ≤
      (P.card + 1 : ℝ)^h + (N : ℝ) / D * loss P / 2^h := by
  induction P using Finset.induction_on_max generalizing D h with
  | empty =>
    simpa [dens, loss] using
      le_trans (cnt_empty A N D hD) (le_add_of_nonneg_right
        (show 0 ≤ (N : ℝ) / D / 2^h by positivity))
  | insert p P hlt ih =>
    have hnot : p ∉ P := fun h ↦ (hlt p h).false
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q h ↦ hP q (mem_insert_of_mem h)
    have hp := hP p (mem_insert_self _ _)
    have hc' : ∀ q ∈ P, Nat.Coprime D q := fun q h ↦ hc q (mem_insert_of_mem h)
    have hcp := hc p (mem_insert_self _ _)
    cases h with
    | zero =>
      obtain ⟨ha,hb,hc₁,_⟩ := products (insert p P) hP
      have low : 0 ≤ dens (insert p P) := le_trans (by positivity) ha
      have upp : cnt A N D (insert p P) ≤ cnt A N D ∅ := by
        unfold cnt
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro x hx
        obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h₁,h₂,by simp⟩
      have ca : 0 ≤ cnt A N D (insert p P) := by unfold cnt; positivity
      have cb := (abs_le.mp (cnt_empty A N D hD)).2
      have cn : 0 ≤ (N : ℝ) / D := by positivity
      rw [pow_zero, pow_zero, div_one, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb cn,
        mul_le_mul_of_nonneg_left hc₁ cn, mul_nonneg cn low]
    | succ h =>
      have hcp' : ∀ q ∈ P, Nat.Coprime (D*p) q := by
        intro q hq
        exact Nat.coprime_mul_iff_left.mpr ⟨hc' q hq,
          hp.coprime_iff_not_dvd.mpr (fun he ↦
            (hlt q hq).not_ge (Nat.le_of_dvd (hP' q hq).pos he))⟩
      have hP1 := ih hP' (h+1) D hD hc'
      have hP2 := ih hP' h (D*p) (Nat.mul_pos hD hp.pos) hcp'
      have e : cnt A N D (insert p P) - (N : ℝ) / D * dens (insert p P) =
          (cnt A N D P - (N : ℝ) / D * dens P) -
          (cnt A N (D*p) P - (N : ℝ) / ↑(D*p) * dens P) := by
        rw [cnt_rec A N D p P hcp, Nat.cast_mul, dens, prod_insert hnot, dens]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [e]
      apply (abs_sub _ _).trans
      apply (add_le_add hP1 hP2).trans
      rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      have hh : (P.card + 1 : ℝ)^(h+1) + (P.card + 1 : ℝ)^h ≤
          (P.card + 1 + 1 : ℝ)^(h+1) := by
        rw [pow_succ, pow_succ, ← mul_add_one]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      rw [add_add_add_comm]
      apply add_le_add hh
      rw [Nat.cast_mul, loss, loss, prod_insert hnot, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      exact le_of_eq (by ring)

private lemma sieve_hit (A N h M : ℕ) (hM : 0 < M)
    (hN : 2 * (M.primeFactors.card + 1)^(h+1) < N)
    (hh : 2 * (M.primeFactors.card + 1)^3 < 2^h) :
    ∃ x ∈ Ioc A (A+N), Nat.Coprime M x := by
  let P := M.primeFactors
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  obtain ⟨ha,_,_,hd⟩ := products P hP
  have e := (abs_le.mp (sieve_error A N P hP h 1 (by decide) (by simp))).1
  rw [Nat.cast_one, div_one] at e
  let w := (P.card + 1 : ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hN' : 2 * w^(h+1) < (N : ℝ) := by unfold w P; exact_mod_cast hN
  have hh' : 2 * w^3 < (2 : ℝ)^h := by unfold w P; exact_mod_cast hh
  have hNp : 0 < (N : ℝ) := lt_trans (by positivity) hN'
  have h₁ : w^h < (N : ℝ) / (2*w) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [pow_succ] at hN'
    linarith
  have h₂ : (N : ℝ) * loss P / 2^h < (N : ℝ) / (2*w) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hNp.le)
      (show 0 ≤ 2*w by positivity))
    change (N : ℝ) * w^2 * (2*w) < _
    linarith [mul_lt_mul_of_pos_left hh' hNp]
  have h₃ : (N : ℝ) / (2*w) + N / (2*w) ≤ N * dens P := by
    calc
      _ = (N : ℝ) * (1/w) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hNp.le
  have hn : 0 < cnt A N 1 P := by
    change -(w^h + (N : ℝ) * loss P / 2^h) ≤ _ at e
    linarith
  unfold cnt at hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hn)
  obtain ⟨hxi,_,hxp⟩ := mem_filter.mp hx
  exact ⟨x,hxi,Nat.coprime_of_dvd (fun p hp hdvd ↦
    hxp p (Nat.mem_primeFactors.mpr ⟨hp,hdvd,hM.ne'⟩))⟩

/-- An interval bound using only the number of prime factors of the modulus. -/
private lemma short_coprime (A n M : ℕ) (hM : 0 < M) (hn : 4 ≤ n)
    (hbig : n^22 < 2^n) (hsmall : M ≤ 2^(n^6+n+1)) :
    ∃ x ∈ Ioc A (A + 2^(n^2)), Nat.Coprime M x := by
  let w := M.primeFactors.card + 1
  have hsize : 2^M.primeFactors.card ≤ M := by
    calc
      _ = ∏ _p ∈ M.primeFactors, (2 : ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ M.primeFactors, p :=
        prod_le_prod' (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have hc := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hsize.trans hsmall)
  have hw : w ≤ n^7 := by
    have hl : n ≤ n^6 := by
      simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 1 ≤ 6)
    have hk : n^6 * 4 ≤ n^6 * n := Nat.mul_le_mul_left _ hn
    unfold w
    rw [show n^7 = n^6 * n by ring]
    omega
  have hb : 2*w^3 < 2^n := by
    calc
      _ ≤ n * (n^7)^3 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hw 3)
      _ = n^22 := by ring
      _ < _ := hbig
  refine sieve_hit A _ n M hM ?_ hb
  change 2 * w^(n+1) < _
  calc
    _ ≤ 2^n * w^(3*n) := Nat.mul_le_mul
      (by have := Nat.lt_two_pow_self (n := n); omega)
      (Nat.pow_le_pow_right (by unfold w; omega) (by omega))
    _ = (2*w^3)^n := by rw [mul_pow, ← pow_mul]
    _ < (2^n)^n := Nat.pow_lt_pow_left hb (by omega)
    _ = 2^(n^2) := by rw [← pow_mul, pow_two]

private lemma sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

private lemma sopfr_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    sopfr (x*y) = sopfr x + sopfr y := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul hx.ne' hy.ne').sum_eq, List.sum_append]

private lemma sopfr_pos {x : ℕ} (hx : 1 < x) : 0 < sopfr x := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ ((Nat.primeFactorsList_ne_nil x).mpr hx)
  exact (Nat.prime_of_mem_primeFactorsList hp).pos.trans_le (List.le_sum_of_mem hp)

private lemma sopfr_le {x : ℕ} (hx : 0 < x) : sopfr x ≤ x := by
  have aux (l : List ℕ) (h : ∀ v ∈ l, 2 ≤ v) :
      l.sum ≤ l.prod ∧ (l = [] ∨ 2 ≤ l.prod) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
      obtain ⟨u,v⟩ := ih hl
      rcases v with rfl | hv
      · simp [ha]
      · rw [List.sum_cons, List.prod_cons]
        exact ⟨by nlinarith, Or.inr (by nlinarith)⟩
  have e := (aux x.primeFactorsList (fun _ hp ↦
    (Nat.prime_of_mem_primeFactorsList hp).two_le)).1
  rwa [Nat.prod_primeFactorsList hx.ne'] at e

/-- Repeatedly subtract a prime of size at least half the available remainder. -/
private lemma realize (b r : ℕ) (hr : 2 ≤ r) (hle : r ≤ 2^b + 2) :
    ∃ t : ℕ, 0 < t ∧ sopfr t = r ∧ t ≤ 2^((b+2)^2) := by
  induction b generalizing r with
  | zero =>
    norm_num at hle
    rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
    · exact ⟨2,by decide,sopfr_prime Nat.prime_two,by decide⟩
    · exact ⟨3,by decide,sopfr_prime Nat.prime_three,by decide⟩
  | succ b ih =>
    by_cases h : r ≤ 2^b + 2
    · obtain ⟨t,ht,hs,hb⟩ := ih r hr h
      exact ⟨t,ht,hs,hb.trans (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_left (by omega) 2))⟩
    have hb : 0 < 2^b := by positivity
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((r-2)/2) (by omega)
    rw [pow_succ] at hle
    obtain ⟨t,ht,hs,htb⟩ := ih (r-p) (by omega) (by omega)
    refine ⟨p*t,Nat.mul_pos hp.pos ht,?_,?_⟩
    · rw [sopfr_mul hp.pos ht, sopfr_prime hp, hs]
      omega
    · calc
        _ ≤ 2^(b+1) * 2^((b+2)^2) := Nat.mul_le_mul (by rw [pow_succ]; omega) htb
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private lemma large_scale (C : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ C ≤ n ∧ n^22 < 2^n := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 22 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop (max 4 C)).and he).exists
  refine ⟨n, by omega, by omega, ?_⟩
  change (n : ℝ)^22 / 2^n < 1 at hn'
  rw [div_lt_iff₀ (by positivity), one_mul] at hn'
  exact_mod_cast hn'

private lemma scale_cost {n : ℕ} (hn : 4 ≤ n) : n + (n^2 + 2)^2 ≤ n^6 := by
  have ha : n ≤ n^2 := by nlinarith
  have hb : (n^2 + 2)^2 ≤ (2*n^2)^2 := Nat.pow_le_pow_left (by omega) 2
  have hc : n ≤ n^4 := by nlinarith [Nat.pow_le_pow_left ha 2]
  have hd : 5*n^4 ≤ n^2*n^4 := Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

/-- A fixed bound K suffices for all possible common prime divisors p
when the preceding prime factor sum is at most 2K. -/
private lemma small_multipliers (Q d : ℕ) (hQ : 0 < Q) (hd : 0 < d) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ p S : ℕ, p.Prime → 0 < S → S ≤ 2*K →
      ∃ t : ℕ, Q ≤ t ∧ Q ∣ t ∧ t ≤ K ∧
        Nat.Coprime d (sopfr (p*t)) ∧ Nat.Coprime (sopfr (p*t)) S := by
  obtain ⟨n,hn,hnd,hbig⟩ := large_scale (max Q d)
  let K := 2^(n^6)
  have hk : 2 ≤ K := by
    have h : 0 < n^6 := by positivity
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n^6 by omega)
  refine ⟨K,hk,?_⟩
  intro p S hp hS hSK
  have hd' : d ≤ 2^n := by have := Nat.lt_two_pow_self (n := n); omega
  have hsmall : d*S ≤ 2^(n^6+n+1) := by
    calc
      _ ≤ 2^n * (2*K) := Nat.mul_le_mul hd' hSK
      _ = _ := by unfold K; rw [pow_succ, pow_add]; ring
  let A := p + sopfr Q + 1
  obtain ⟨x,hx,hcop⟩ := short_coprime A n (d*S) (Nat.mul_pos hd hS) hn hbig hsmall
  obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hx
  let r := x - (p + sopfr Q)
  have hr : 2 ≤ r := by unfold A at hxl; unfold r; omega
  have hrl : r ≤ 2^(n^2)+2 := by unfold A at hxu; unfold r; omega
  obtain ⟨v,hv,hsv,hvb⟩ := realize (n^2) r hr hrl
  have he : sopfr (p*(Q*v)) = x := by
    rw [sopfr_mul hp.pos (Nat.mul_pos hQ hv), sopfr_prime hp, sopfr_mul hQ hv, hsv]
    unfold r
    unfold A at hxl
    omega
  rw [Nat.coprime_mul_iff_left] at hcop
  refine ⟨Q*v,Nat.le_mul_of_pos_right _ hv,dvd_mul_right _ _,?_,he.symm ▸ hcop.1,
    he.symm ▸ hcop.2.symm⟩
  calc
    _ ≤ 2^n * 2^((n^2+2)^2) := Nat.mul_le_mul (by
      have := Nat.lt_two_pow_self (n := n)
      omega) hvb
    _ ≤ K := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (scale_cost hn)

/-- The sequence shifted past the initial 1. -/
private noncomputable def u (i : ℕ) := (terms i).headD 0

private lemma len_terms (i : ℕ) : (terms i).length = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [terms, ih]

private lemma a_first : a 1 = 1 := by
  unfold a
  rw [List.getD_reverse _ (by rw [len_terms]; omega), len_terms]
  rfl

private lemma a_u (i : ℕ) : a (i+2) = u i := by
  unfold a
  rw [List.getD_reverse _ (by rw [len_terms]; omega), len_terms,
    show i+2+2-1-(i+2-1) = 2 by omega]
  rw [terms, terms, List.getD_cons_succ, List.getD_cons_succ]
  unfold u
  cases terms i <;> rfl

private lemma mem_terms (i x : ℕ) : x ∈ terms i ↔ x = 1 ∨ ∃ j ≤ i, u j = x := by
  induction i with
  | zero =>
    have h : u 0 = 2 := rfl
    simp [terms, h, or_comm, eq_comm]
  | succ i ih =>
    have he : terms (i+1) = u (i+1) :: terms i := rfl
    rw [he, List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨j,hj,hx⟩)
      · exact Or.inr ⟨i+1,le_rfl,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j,by omega,hx⟩
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact Or.inr (Or.inl h)
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)

private def available (i : ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∉ terms i ∧ 1 < Nat.gcd x (u i) ∧ Nat.Coprime (sopfr x) (sopfr (u i))}

private lemma least_of_big (i : ℕ) (h : 1 < u i) :
    IsLeast (available i) (u (i+1)) := by
  let B := (terms i).toFinset.sup id
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (B + sopfr (u i) + 1)
  have hc : Nat.Coprime p (sopfr (u i)) := hpr.coprime_iff_not_dvd.mpr
    (fun hd ↦ by have := Nat.le_of_dvd (sopfr_pos h) hd; omega)
  have hu : 0 < u i := by omega
  have hn : p*u i ∉ terms i := by
    intro hm
    have hle : p*u i ≤ B := le_sup (f := id) (List.mem_toFinset.mpr hm)
    have := Nat.le_mul_of_pos_right p hu
    omega
  change IsLeast (available i) (sInf (available i))
  apply isLeast_csInf
  refine ⟨p*u i,Nat.mul_pos hpr.pos hu,hn,by simpa,?_⟩
  rw [sopfr_mul hpr.pos hu, sopfr_prime hpr, Nat.Coprime, Nat.gcd_add_self_left]
  exact hc

private lemma u_big (i : ℕ) : 1 < u i := by
  induction i with
  | zero => exact (by decide : 1 < 2)
  | succ i ih =>
    obtain ⟨hp,_,hg,_⟩ := (least_of_big i ih).1
    exact hg.trans_le (Nat.gcd_le_left _ hp)

private lemma least (i : ℕ) : IsLeast (available i) (u (i+1)) :=
  least_of_big i (u_big i)

private lemma inj : Function.Injective u := by
  have aux (i j : ℕ) (h : i < j) : u i ≠ u j := by
    obtain _ | j := j
    · omega
    intro he
    exact (least j).1.2.1 ((mem_terms j (u (j+1))).mpr (Or.inr ⟨i,by omega,he⟩))
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (aux i j h he).elim
  · exact h
  · exact (aux j i h he.symm).elim

private lemma escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < u i := by
  have ht := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact eventually_atTop.1 (ht.eventually (eventually_gt_atTop B))

/-- If m were missing, a sufficiently large multiple of m whose factor sum
is coprime to that of m could never have been used. -/
private lemma omitted {m : ℕ} (hm : 1 < m) (hmiss : ∀ i, u i ≠ m) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ z : ℕ, Q ≤ z → Q ∣ z → Nat.Coprime (sopfr m) (sopfr z) →
      ∀ i, z ∉ terms i := by
  obtain ⟨N,hN⟩ := escapes m
  let B := (terms N).toFinset.sup id
  let Q := m*(B+1)
  have hQ : 1 < Q := hm.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hB : B < Q := (Nat.lt_succ_self B).trans_le (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨Q,hQ,?_⟩
  intro z hz hd hc i hi
  rcases (mem_terms i z).mp hi with rfl | ⟨j,_,rfl⟩
  · omega
  have hj : N < j := by
    by_contra! hj
    have hh : u j ∈ terms N := (mem_terms N _).mpr (Or.inr ⟨j,hj,rfl⟩)
    have : u j ≤ B := le_sup (f := id) (List.mem_toFinset.mpr hh)
    omega
  have hnm : m ∉ terms j := by
    rw [mem_terms]
    rintro (h | ⟨k,_,hk⟩)
    · omega
    · exact hmiss k hk
  have hdiv : m ∣ u j := (dvd_mul_right m (B+1)).trans hd
  have hcand : m ∈ available j :=
    ⟨by omega,hnm,by rwa [Nat.gcd_eq_left hdiv],hc⟩
  exact (hN (j+1) (by omega)).not_ge ((least j).2 hcand)

/-- Missing m would give a uniform bound on the entire orbit. At each
step use any prime p shared with the chosen successor. The smaller
candidate p*t bounds the successor's cofactor by K. -/
private lemma onto_tail {m : ℕ} (hm : 1 < m) : ∃ i, u i = m := by
  by_contra! hmiss
  obtain ⟨Q,hQ,hn⟩ := omitted hm hmiss
  obtain ⟨K,hK,hmult⟩ := small_multipliers Q (sopfr m) (by omega) (sopfr_pos hm)
  have bound (i : ℕ) :
      u i ≤ K*K ∧ sopfr (u i) ≤ 2*K ∧ ∀ p : ℕ, p.Prime → p ∣ u i → p ≤ K := by
    induction i with
    | zero =>
      have h₂ : u 0 = 2 := rfl
      rw [h₂,sopfr_prime Nat.prime_two]
      refine ⟨by nlinarith,by omega,?_⟩
      exact fun _ _ hp ↦ (Nat.le_of_dvd (by decide : 0 < 2) hp).trans hK
    | succ i ih =>
      have hstep := least i
      have hg := hstep.1.2.2.1
      obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
      have hpx := hpg.trans (Nat.gcd_dvd_right _ _)
      have hpy := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpk := ih.2.2 p hp hpx
      obtain ⟨t,hqt,hdt,htk,hmt,hts⟩ :=
        hmult p _ hp (sopfr_pos (u_big i)) ih.2.1
      have hpt : Q ≤ p*t := hqt.trans (Nat.le_mul_of_pos_left _ hp.pos)
      have hnew := hn (p*t) hpt (hdt.trans (dvd_mul_left _ _)) hmt i
      have hshare : 1 < Nat.gcd (p*t) (u i) :=
        hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.dvd_gcd (dvd_mul_right _ _) hpx))
      have hy : u (i+1) ≤ p*t := hstep.2 ⟨by omega,hnew,hshare,hts⟩
      obtain ⟨w,hw⟩ := hpy
      have hwpos : 0 < w := by
        have := hstep.1.1
        rw [hw] at this
        exact Nat.pos_of_mul_pos_left this
      rw [hw] at hy ⊢
      have hwk := (Nat.le_of_mul_le_mul_left hy hp.pos).trans htk
      rw [sopfr_mul hp.pos hwpos, sopfr_prime hp]
      refine ⟨Nat.mul_le_mul hpk hwk,by have := sopfr_le hwpos; omega,?_⟩
      intro q hq hqd
      rcases hq.dvd_mul.mp hqd with hqp | hqw
      · exact (Nat.le_of_dvd hp.pos hqp).trans hpk
      · exact (Nat.le_of_dvd hwpos hqw).trans hwk
  obtain ⟨i,hi⟩ := escapes (K*K)
  exact (hi i le_rfl).not_ge (bound i).1

private lemma a_big {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hn
  rw [hi, add_comm, a_u]
  exact u_big i

theorem permutation : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h, a_first]
    · exact (a_big h).le
  · intro n hn m hm he
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    rcases Nat.eq_or_lt_of_le hn with h | h <;> rcases Nat.eq_or_lt_of_le hm with k | k
    · omega
    · rw [← h, a_first] at he
      exact ((a_big k).ne he).elim
    · rw [← k, a_first] at he
      exact ((a_big h).ne' he).elim
    · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n from h)
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from k)
      rw [hi,hj,add_comm 2 i,add_comm 2 j,a_u,a_u] at he
      have := inj he
      omega
  · intro m hm
    change 1 ≤ m at hm
    rcases Nat.eq_or_lt_of_le hm with h | h
    · exact ⟨1,by decide,a_first.trans h⟩
    obtain ⟨i,hi⟩ := onto_tail h
    exact ⟨i+2,show 1 ≤ i+2 by omega,(a_u i).trans hi⟩

end A370501

theorem oma_root_main_oeis_a370501 : type_of% @OMA.S_oeis_a370501.main := A370501.permutation

-- Tail helpers (Claude Code). For an odd prime c and bounds B, d (0 < d): with a prime P > c + 2B + d + 4 (odd),
-- j := (P - c) / 2 gives m := c * 2 ^ j with sopfr m = c + 2 j = P (coprime to d), c ∣ m, m even, B < m.
open OMA.S_oeis_a370501 in
private theorem a370501_tail_key (c : ℕ) (hc : c.Prime) (hco : Odd c) (B d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, B < m ∧ c ∣ m ∧ Even m ∧ Nat.Coprime d (sopfr m) := by
  have hc0 : c ≠ 0 := hc.ne_zero
  have hs : ∀ j : ℕ, sopfr (c * 2 ^ j) = c + 2 * j := by
    intro j
    induction j with
    | zero =>
      have h1 : sopfr c = c := by
        unfold sopfr
        rw [Nat.primeFactorsList_prime hc, List.sum_singleton]
      simpa using h1
    | succ j ih =>
      have hne : c * 2 ^ j ≠ 0 := mul_ne_zero hc0 (pow_ne_zero j two_ne_zero)
      rw [pow_succ, ← mul_assoc]
      unfold sopfr at ih ⊢
      rw [(Nat.perm_primeFactorsList_mul hne two_ne_zero).sum_eq, List.sum_append,
        Nat.primeFactorsList_prime Nat.prime_two, List.sum_singleton]
      omega
  obtain ⟨P, hPle, hP⟩ := Nat.exists_infinite_primes (c + 2 * B + d + 5)
  have hPodd : Odd P := hP.odd_of_ne_two (by omega)
  obtain ⟨u, hu⟩ := hco
  obtain ⟨v, hv⟩ := hPodd
  have hj : c + 2 * (v - u) = P := by omega
  have hjB : B < v - u := by omega
  have hpow : v - u < 2 ^ (v - u) := Nat.lt_two_pow_self
  have hcm : 2 ^ (v - u) ≤ c * 2 ^ (v - u) := Nat.le_mul_of_pos_left _ hc.pos
  refine ⟨c * 2 ^ (v - u), by omega, dvd_mul_right c _, ?_, ?_⟩
  · rw [even_iff_two_dvd]
    exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) c
  · rw [hs, hj]
    have hnd : ¬ P ∣ d := fun h => by
      have := Nat.le_of_dvd hd h
      omega
    exact ((Nat.Prime.coprime_iff_not_dvd hP).mpr hnd).symm

-- Every initial segment of values is bounded.
open OMA.S_oeis_a370501 in
private theorem a370501_tail_bound (N : ℕ) : ∃ B : ℕ, ∀ i, i < N → a i ≤ B := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + a N, fun i hi => ?_⟩
    by_cases h : i < N
    · have := hB i h
      omega
    · have hiN : i = N := by omega
      subst hiN
      omega

-- H1: a value m = 3 * 2 ^ j above every a i (i < N) with sopfr m coprime to d occurs (root SurjOn) at an index n,
-- and n ≥ N since a n = m exceeds the bound on earlier values.
open OMA.S_oeis_a370501 in
theorem OMA.solution : OMA.R_oeis_a370501_R1.H1 := by
  intro d hd N
  obtain ⟨B, hB⟩ := a370501_tail_bound N
  obtain ⟨m, hBm, _, hev, hcop⟩ := a370501_tail_key 3 Nat.prime_three ⟨1, rfl⟩ B d hd
  obtain ⟨n, hn, hnm⟩ := oma_root_main_oeis_a370501.surjOn (show m ∈ {m : ℕ | 1 ≤ m} from (show 1 ≤ m by omega))
  refine ⟨n, ?_, ?_, ?_⟩
  · by_contra hlt
    have := hB n (by omega)
    omega
  · rw [hnm]
    exact hev
  · rw [hnm]
    exact hcop
