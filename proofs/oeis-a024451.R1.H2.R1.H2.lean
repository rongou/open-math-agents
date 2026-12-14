import OMAReductions.R_oeis_a024451_R1_H2_R1

-- Step oeis-a024451.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a024451.R1.H2.R1
-- H2 := ∀ r : ℕ, r.Prime → 10000 < r → r ≤ 100000 → r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r
-- Certificate: write the sum of 1/p over the primes p < r as N / D with D the product of those primes.
-- A kernel run over k < 131072 (2^17 steps by doubling, idle above 100000) builds (N, D) and checks that N mod r is nonzero for every prime r in (10000, 100000].
-- Primality inside the run is trial division by the 65 primes up to 313 (enough below 317 squared).
-- Since r is coprime to the reduced denominator, r never divides a (count r), so the hypothesis is vacuous.

namespace A024451BandTwo

/-- Trial division from `d` on, with fuel: true when no `m ≥ d` with `m * m ≤ p` divides `p`. -/
def tr (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if p < d * d then true else if p % d = 0 then false else tr p f (d + 1)

theorem tr_iff (p : ℕ) : ∀ f d : ℕ,
    tr p f d = true ↔ ∀ m, d ≤ m → m < d + f → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero =>
    intro d
    simp only [tr, true_iff]
    intro m h1 h2
    omega
  | succ f ih =>
    intro d
    simp only [tr]
    by_cases h : p < d * d
    · simp only [h, if_true, true_iff]
      intro m hm _ hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h, if_false]
      by_cases h2 : p % d = 0
      · simp only [h2, if_true]
        constructor
        · intro hf; exact absurd hf (by decide)
        · intro hall
          exact absurd (Nat.dvd_of_mod_eq_zero h2) (hall d le_rfl (by omega) (by omega))
      · simp only [h2, if_false, ih]
        constructor
        · intro hall m hm1 hm2 hm3
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
          · intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
          · exact hall m (by omega) (by omega) hm3
        · intro hall m hm1 hm2 hm3
          exact hall m (by omega) (by omega) hm3

def isP (p : ℕ) : Bool := decide (2 ≤ p) && tr p p 2

theorem isP_iff (p : ℕ) : isP p = true ↔ p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, tr_iff]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega) hnp
    have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
    have hm2 := hmp.two_le
    have hmle : p.minFac ≤ p := Nat.minFac_le (by omega)
    exact hall p.minFac hm2 (by omega) (by nlinarith) (Nat.minFac_dvd p)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro m hm1 _ hm3 hdvd
    rcases hp.eq_one_or_self_of_dvd m hdvd with h | h
    · omega
    · subst h
      have := hp.two_le
      nlinarith


/-- The primes up to 313. -/
def SP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

theorem SP_pw : SP.Pairwise (· < ·) := by decide +kernel

theorem SP_two : ∀ q ∈ SP, 2 ≤ q := by decide +kernel

theorem SP_chk : (List.range 317).all (fun p => !isP p || SP.contains p) = true := by
  decide +kernel

theorem SP_all (p : ℕ) (hp : p.Prime) (h : p < 317) : p ∈ SP := by
  have := SP_chk
  rw [List.all_eq_true] at this
  have h2 := this p (List.mem_range.2 h)
  rw [(isP_iff p).2 hp] at h2
  simpa using h2

/-- Trial division by a sorted list, stopping at the first divisor or the first `q` with `k < q * q`. -/
def trL (k : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => Nat.blt k (q * q) || (k % q != 0 && trL k qs)

theorem trL_sound (k : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → trL k L = true →
    ∀ q ∈ L, q * q ≤ k → ¬ q ∣ k := by
  intro L
  induction L with
  | nil => intro _ _ q hq; simp at hq
  | cons q qs ih =>
    intro hpw ht x hx hxx
    rw [List.pairwise_cons] at hpw
    simp only [trL, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    rcases List.mem_cons.1 hx with rfl | hx'
    · rcases ht with ht | ⟨ht, _⟩
      · omega
      · exact fun hd => ht (Nat.mod_eq_zero_of_dvd hd)
    · rcases ht with ht | ⟨_, ht⟩
      · have hlt := hpw.1 x hx'
        have : q * q ≤ x * x := Nat.mul_le_mul hlt.le hlt.le
        omega
      · exact ih hpw.2 ht x hx' hxx

theorem trL_complete (k : ℕ) (hk : k.Prime) : ∀ L : List ℕ, (∀ q ∈ L, 2 ≤ q) → trL k L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons q qs ih =>
    intro h2
    simp only [trL, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hq : k < q * q
    · exact Or.inl hq
    · right
      refine ⟨?_, ih (fun x hx => h2 x (List.mem_cons_of_mem q hx))⟩
      intro hm
      have hq2 := h2 q (List.mem_cons_self)
      rcases hk.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hm) with h | h
      · omega
      · subst h
        have := hk.two_le
        nlinarith

def isQ (k : ℕ) : Bool := Nat.ble 2 k && trL k SP

theorem isQ_iff (k : ℕ) (hk : k < 100489) : isQ k = true ↔ k.Prime := by
  simp only [isQ, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega) hnp
    have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
    have hm2 := hmp.two_le
    have hlt : k.minFac < 317 := by nlinarith
    exact trL_sound k SP SP_pw ht k.minFac (SP_all _ hmp hlt) (by nlinarith) (Nat.minFac_dvd k)
  · intro hp
    exact ⟨hp.two_le, trL_complete k hp SP SP_two⟩

def stepS (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  bif Nat.ble k 100000 && isQ k then (s.1 * k + s.2, s.2 * k) else s

def F : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => stepS k (F k)

theorem F_spec (r : ℕ) (hr : r ≤ 100001) : ((F r).1 : ℚ) =
    (∑ p ∈ (Finset.range r).filter Nat.Prime, (1 : ℚ) / p) * (F r).2 := by
  induction r with
  | zero => simp [F]
  | succ k ih =>
    have ih := ih (by omega)
    have hg : Nat.ble k 100000 = true := by simp only [Nat.ble_eq]; omega
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hk : k.Prime
    · have hb : isQ k = true := (isQ_iff k (by omega)).2 hk
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne_zero
      have hnot : k ∉ (Finset.range k).filter Nat.Prime := by simp
      rw [if_pos hk, Finset.sum_insert hnot]
      simp only [F, stepS, hb, hg, Bool.and_self, cond_true]
      push_cast
      rw [ih]
      field_simp
      ring
    · have hb : isQ k = false := by
        cases h : isQ k
        · rfl
        · exact absurd ((isQ_iff k (by omega)).1 h) hk
      rw [if_neg hk]
      simp only [F, stepS, hb, Bool.and_false, cond_false]
      exact ih

/-- One step of the run on `(k, (a, b))`: at a prime `k ≤ 100000` move `a / b` to `a / b + 1 / k`,
after checking `k ∤ a` when `k > 10000`; a failed check pushes `k` far away. -/
def gstep (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  bif Nat.ble t.1 100000 && isQ t.1 then
    (bif t.2.1 % t.1 == 0 && Nat.blt 10000 t.1 then (t.1 + 200001, t.2)
     else (t.1 + 1, t.2.1 * t.1 + t.2.2, t.2.2 * t.1))
  else (t.1 + 1, t.2)

/-- `2 ^ d` steps, by doubling; the always-true test forces the first half before the second
(keeps the kernel recursion shallow). -/
def dbl : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, t => gstep t
  | d + 1, t => bif Nat.ble 0 (dbl d t).1 then dbl d (dbl d t) else t

theorem dbl_eq : ∀ d t, dbl d t = gstep^[2 ^ d] t := by
  intro d
  induction d with
  | zero => intro t; simp [dbl]
  | succ d ih =>
    intro t
    have h0 : Nat.ble 0 (dbl d t).1 = true := by simp
    rw [dbl, h0, cond_true, ih, ih, ← Function.iterate_add_apply, pow_succ, mul_two]

theorem gmono (s : ℕ × ℕ × ℕ) : s.1 + 1 ≤ (gstep s).1 := by
  rcases s with ⟨k, a, b⟩
  simp only [gstep]
  cases h1 : (Nat.ble k 100000 && isQ k) <;> cases h2 : (a % k == 0 && Nat.blt 10000 k) <;>
    simp

theorem inv : ∀ j : ℕ, j ≤ (gstep^[j] (0, 0, 1)).1 ∧ ((gstep^[j] (0, 0, 1)).1 = j →
    (gstep^[j] (0, 0, 1)).2 = F (min j 100001) ∧
      ∀ r, r < j → 10000 < r → r ≤ 100000 → r.Prime → (F r).1 % r ≠ 0) := by
  intro j
  induction j with
  | zero => simp [F]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hge, himp⟩ := ih
    generalize gstep^[j] (0, 0, 1) = t at hge himp ⊢
    by_cases hj : t.1 = j
    · obtain ⟨h2, hall⟩ := himp hj
      obtain ⟨k, a, b⟩ := t
      simp only at hj h2
      subst hj
      by_cases hg : (Nat.ble k 100000 && isQ k) = true
      · rw [Bool.and_eq_true] at hg
        have hkl : k ≤ 100000 := by simpa using hg.1
        rw [show min k 100001 = k by omega] at h2
        have hF1 : F (k + 1) = (a * k + b, b * k) := by
          simp only [F, stepS, hg.1, hg.2, Bool.and_self, cond_true, ← h2]
        by_cases hf : (a % k == 0 && Nat.blt 10000 k) = true
        · have hs : gstep (k, a, b) = (k + 200001, a, b) := by
            simp only [gstep, hg.1, hg.2, Bool.and_self, cond_true, hf]
          rw [hs]
          exact ⟨by simp only; omega, fun h => absurd h (by simp only; omega)⟩
        · have hf' : (a % k == 0 && Nat.blt 10000 k) = false := Bool.eq_false_iff.2 hf
          have hs : gstep (k, a, b) = (k + 1, a * k + b, b * k) := by
            simp only [gstep, hg.1, hg.2, Bool.and_self, cond_true, hf', cond_false]
          rw [hs]
          refine ⟨le_rfl, fun _ => ⟨?_, ?_⟩⟩
          · rw [show min (k + 1) 100001 = k + 1 by omega, hF1]
          · intro r hr h1 h3 hp
            rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | heq
            · exact hall r hr h1 h3 hp
            · rw [heq] at h1 ⊢
              rw [← h2]
              have hb : Nat.blt 10000 k = true := by simpa using h1
              rw [hb] at hf'
              simpa using hf'
      · have hgf : (Nat.ble k 100000 && isQ k) = false := Bool.eq_false_iff.2 hg
        have hs : gstep (k, a, b) = (k + 1, a, b) := by
          simp only [gstep, hgf, cond_false]
        rw [hs]
        refine ⟨le_rfl, fun _ => ⟨?_, ?_⟩⟩
        · by_cases hkl : k ≤ 100000
          · rw [show min (k + 1) 100001 = k + 1 by omega]
            rw [show min k 100001 = k by omega] at h2
            simp only [F, stepS, hgf, cond_false, h2]
          · rw [show min (k + 1) 100001 = 100001 by omega]
            rw [show min k 100001 = 100001 by omega] at h2
            exact h2
        · intro r hr h1 h3 hp
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | heq
          · exact hall r hr h1 h3 hp
          · exfalso
            rw [heq] at h3 hp
            rw [Bool.and_eq_true] at hg
            exact hg ⟨by simpa using h3, (isQ_iff k (by omega)).2 hp⟩
    · have hlt : j < t.1 := lt_of_le_of_ne hge (Ne.symm hj)
      have hmono := gmono t
      exact ⟨by omega, fun h => absurd h (by omega)⟩

set_option maxHeartbeats 1000000000 in
theorem cert : (dbl 17 (0, 0, 1)).1 = 131072 := by
  decide +kernel

theorem go_sound (r : ℕ) (h1 : 10000 < r) (h3 : r ≤ 100000) (hp : r.Prime) : (F r).1 % r ≠ 0 := by
  have h := (inv (2 ^ 17)).2
  rw [← dbl_eq] at h
  exact (h (by rw [cert]; norm_num)).2 r (lt_of_le_of_lt h3 (by norm_num)) h1 h3 hp

theorem sum_eq (r : ℕ) :
    ∑ i ∈ Finset.range (Nat.count Nat.Prime r), (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ) =
      ∑ p ∈ (Finset.range r).filter Nat.Prime, (1 : ℚ) / p := by
  have himg : (Finset.range (Nat.count Nat.Prime r)).image (Nat.nth Nat.Prime) =
      (Finset.range r).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.nth_lt_of_lt_count hi, Nat.prime_nth_prime i⟩
    · rintro ⟨hp, hpp⟩
      exact ⟨Nat.count Nat.Prime p, Nat.count_strict_mono hpp hp, Nat.nth_count hpp⟩
  rw [← himg, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.nth_injective Nat.infinite_setOfPred_prime hxy

end A024451BandTwo

open A024451BandTwo in
theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1.H2 := by
  intro r hr h1 h2 hdiv _
  exfalso
  have hchk := go_sound r h1 h2 hr
  set S : ℚ := ∑ i ∈ Finset.range (Nat.count Nat.Prime r), (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ)
    with hS
  have ha : OMA.S_oeis_a024451.a (Nat.count Nat.Prime r) = S.num.natAbs := rfl
  rw [ha] at hdiv
  have hF := F_spec r (by omega)
  rw [← sum_eq r, ← hS] at hF
  have key : (S.num : ℚ) * (F r).2 = ((F r).1 : ℚ) * S.den := by
    rw [hF, ← Rat.mul_den_eq_num]
    ring
  have keyZ : S.num * ((F r).2 : ℤ) = ((F r).1 : ℤ) * S.den := by exact_mod_cast key
  have hrnum : (r : ℤ) ∣ S.num := Int.natCast_dvd.mpr hdiv
  have h3 : (r : ℤ) ∣ (((F r).1 * S.den : ℕ) : ℤ) := by
    push_cast
    rw [← keyZ]
    exact Dvd.dvd.mul_right hrnum _
  have h4 : r ∣ (F r).1 * S.den := Int.natCast_dvd_natCast.mp h3
  rcases (Nat.Prime.dvd_mul hr).mp h4 with h5 | h5
  · exact hchk (Nat.mod_eq_zero_of_dvd h5)
  · have hcop : Nat.gcd S.num.natAbs S.den = 1 := S.reduced
    have hg : r ∣ Nat.gcd S.num.natAbs S.den := Nat.dvd_gcd hdiv h5
    rw [hcop] at hg
    exact hr.one_lt.ne' (Nat.dvd_one.mp hg)
