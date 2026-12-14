import OMAReductions.R_oeis_a242171_R1

-- Reduction oeis-a242171.R1.H2.R1 of step oeis-a242171.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a242171_R1_H2_R1

/- Write Q(n) = D(n)/(n-1). The two estimates concern different phenomena.
The first limits square divisors of one term. The second limits its gcd
with the product of earlier normalized terms, omitting three neighbors.
Both are only needed beyond the range of the kernel computation below. -/
def H1 : Prop := ∀ n : ℕ, 1001 ≤ n → ∀ d : ℕ,
    d^2 ∣ numDerangements n / (n-1) → d^4 ≤ numDerangements n / (n-1)

def H2 : Prop := ∀ n : ℕ, 1001 ≤ n →
    (Nat.gcd (numDerangements n / (n-1))
      (∏ k ∈ Finset.Ico 5 (n-3), numDerangements k / (k-1)))^4 ≤
        numDerangements n / (n-1)

/-- A nontrivial part of b coprime to its overlap with s gives a new prime.
The power is only a way of finding a candidate. Coprimality is checked. -/
lemma factor_test (b s : ℕ)
    (test : (let g := Nat.gcd b s
             let q := b / Nat.gcd b (g^32)
             (1 < q && Nat.gcd q g == 1)) = true) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ s := by
  let g := Nat.gcd b s
  let q := b / Nat.gcd b (g^32)
  change (1 < q && Nat.gcd q g == 1) = true at test
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hpb : p ∣ b := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  refine ⟨p, hp, hpb, fun hps => hp.not_dvd_one ?_⟩
  rw [← test.2]
  exact Nat.dvd_gcd hd (Nat.dvd_gcd hpb hps)

/-- The state consists of the index, two consecutive derangement numbers,
and a multiple of all preceding terms from index two onward. -/
lemma scan_sound (len j a b s : ℕ) (hj : 3 ≤ j)
    (ha : a = numDerangements (j-1)) (hb : b = numDerangements j)
    (hs : ∀ k, 1 < k → k < j → numDerangements k ∣ s)
    (checked :
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
        (fun n _ y _ => decide ((n-1)*256^n < y))
        (fun _ next n x y z =>
          let g := Nat.gcd y z
          let q := y / Nat.gcd y (g^32)
          (1 < q && Nat.gcd q g == 1) && next (n+1) y (n*(x+y)) (z*y))
        len j a b s = true) :
    ((j+len-1)*256^(j+len) < numDerangements (j+len)) ∧
    ∀ n : ℕ, j ≤ n → n < j+len →
      ∃ p : ℕ, p.Prime ∧ p ∣ numDerangements n ∧
        ∀ k : ℕ, 1 < k → k < n → ¬ p ∣ numDerangements k := by
  induction len generalizing j a b s with
  | zero =>
    subst b
    exact ⟨of_decide_eq_true checked, fun n h1 h2 => by omega⟩
  | succ len ih =>
    have split {u v : Bool} : (u && v) = true → u = true ∧ v = true := by simp
    obtain ⟨now, later⟩ := split checked
    have next : j * (a + b) = numDerangements (j+1) := by
      have h := numDerangements_add_two (j-1)
      rw [show j-1+2 = j+1 by omega, show j-1+1 = j by omega, ← ha, ← hb] at h
      exact h.symm
    have prev : ∀ k, 1 < k → k < j+1 → numDerangements k ∣ s*b := by
      intro k hk hkj
      by_cases h : k = j
      · rw [h, ← hb]
        exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (hs k hk (by omega)) _
    obtain ⟨last, tail⟩ := ih (j+1) b (j*(a+b)) (s*b) (by omega) hb next prev later
    rw [show j+len.succ = j+1+len by omega]
    refine ⟨last, ?_⟩
    intro n h1 h2
    rcases h1.eq_or_lt with rfl | lt
    · obtain ⟨p,hp,hd,hnew⟩ := factor_test b s now
      exact ⟨p, hp, hb ▸ hd, fun k hk hkn h => hnew (h.trans (hs k hk hkn))⟩
    · exact tail n lt h2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma initial :
    (3+998-1)*256^(3+998) < numDerangements (3+998) ∧
    ∀ n : ℕ, 3 ≤ n → n < 3+998 →
      ∃ p : ℕ, p.Prime ∧ p ∣ numDerangements n ∧
        ∀ k : ℕ, 1 < k → k < n → ¬ p ∣ numDerangements k := by
  apply scan_sound 998 3 1 2 1 (by decide) rfl rfl
  · intro k hk hkj
    have : k = 2 := by omega
    subst k
    exact dvd_refl 1
  · decide +kernel

lemma normalize_derangements (n : ℕ) (hn : 2 ≤ n) :
    (n-1) * (numDerangements n / (n-1)) = numDerangements n := by
  apply Nat.mul_div_cancel'
  have h := numDerangements_add_two (n-2)
  rw [show n-2+2 = n by omega, show n-2+1 = n-1 by omega] at h
  exact ⟨_, h⟩

lemma growth {m : ℕ} (hm : 257 ≤ m)
    (start : (m-1)*256^m < numDerangements m) (n : ℕ) (hn : m ≤ n) :
    256^n < numDerangements n / (n-1) := by
  suffices h : (n-1)*256^n < numDerangements n by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (n-1) hle
    rw [normalize_derangements n (by omega)] at hmul
    exact h.not_ge hmul
  induction n, hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih =>
    have h := numDerangements_add_two (n-1)
    rw [show n-1+2 = n+1 by omega, show n-1+1 = n by omega] at h
    rw [h, Nat.add_sub_cancel, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 256 ≤ n-1 by omega))
        (ih.trans_le (Nat.le_add_left _ _))) (by omega)

/-- A primorial large enough to exceed the product of the first m
derangement numbers (starting at 2). -/
lemma primorial_bound (m : ℕ) (hm : 16 ≤ m) :
    (m^m)^m < primorial (16 * m^2 * (Nat.log 2 m + 1)) := by
  let L := Nat.log 2 m + 1
  let N := 16 * m^2 * L
  have pm : 0 < m := by omega
  have pN : 0 < N := by unfold N L; positivity
  have ml : L ≤ m := Nat.log_lt_self 2 pm.ne'
  have top : N ≤ m^4 := by
    calc
      N ≤ m * m^2 * m := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) ml
      _ = _ := by ring
  have mr : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have pl := Real.log_pos mr
  have logs : Real.log m ≤ (L : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have hi : (N : ℝ) ≤ (m : ℝ)^4 := by exact_mod_cast top
  have root : Real.sqrt N ≤ (m : ℝ)^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by convert hi using 1; ring⟩
  have lo : Real.log N ≤ 4 * Real.log m := by
    simpa using Real.log_le_log (by positivity) hi
  have plus : Real.log ((N : ℝ)+1) ≤ 5 * Real.log m := by
    have e : (N : ℝ)+1 ≤ (m : ℝ)^5 := by
      exact_mod_cast (show N+1 ≤ m^5 from
        top.trans_lt (pow_lt_pow_right₀ (by omega : 1 < m) (by decide : 4 < 5)))
    simpa using Real.log_le_log (by positivity) e
  have err : 2 * Real.sqrt N * Real.log N ≤ 2 * (m:ℝ)^2 * (4 * Real.log m) := by
    have pos := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast pN)
    gcongr
  have mainterm : 16 * (m:ℝ)^2 * Real.log m ≤ (N:ℝ) * Real.log 2 := by
    unfold N
    push_cast
    rw [mul_assoc (16 * (m:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left logs (by positivity)
  have logbound := Chebyshev.theta_ge N
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at logbound
  change (m^m)^m < primorial N
  suffices h : Real.log (↑((m^m)^m) : ℝ) < Real.log (primorial N) by
    exact_mod_cast (Real.log_lt_log_iff (by positivity)
      (by exact_mod_cast primorial_pos N)).mp h
  push_cast
  rw [Real.log_pow, Real.log_pow]
  have saved := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (m:ℝ)^2 by nlinarith) pl.le
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a085807.R2.lean#L380-L385 (via LTS Wiki)
lemma derangements_positive (m : ℕ) : 0 < numDerangements (m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [numDerangements_add_two]
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ ih)

/-- Unconditionally, every m ≥ 16 has a later index with a primitive
prime, at distance bounded using Chebyshev's estimate. A prime missing
from the product through m must occur by index p+1. -/
lemma primitive_in_interval (m : ℕ) (hm : 16 ≤ m) :
    ∃ n : ℕ, m < n ∧ n ≤ 16 * m^2 * (Nat.log 2 m + 1) + 1 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ numDerangements n ∧
        ∀ k : ℕ, 1 < k → k < n → ¬ p ∣ numDerangements k := by
  let N := 16 * m^2 * (Nat.log 2 m + 1)
  let P := ∏ k ∈ Finset.Icc 2 m, numDerangements k
  have pos : 0 < P := by
    refine Finset.prod_pos fun k hk => ?_
    have h := (Finset.mem_Icc.mp hk).1
    simpa only [Nat.sub_add_cancel h] using derangements_positive (k-2)
  have size : P < primorial N := by
    apply lt_of_le_of_lt _ (primorial_bound m hm)
    calc
      P ≤ (m^m)^(Finset.Icc 2 m).card := by
        apply Finset.prod_le_pow_card
        intro k hk
        have hkm := (Finset.mem_Icc.mp hk).2
        have le : numDerangements k ≤ k.factorial := by
          rw [← card_derangements_fin_eq_numDerangements]
          simpa only [Fintype.card_perm, Fintype.card_fin] using
            Fintype.card_le_of_injective
              (Subtype.val : derangements (Fin k) → Equiv.Perm (Fin k)) Subtype.val_injective
        exact le.trans ((Nat.factorial_le hkm).trans m.factorial_le_pow)
      _ ≤ (m^m)^m := Nat.pow_le_pow_right (pow_pos (by omega : 0 < m) m)
        (by rw [Nat.card_Icc]; omega)
  have missing : ∃ p : ℕ, p.Prime ∧ p ≤ N ∧ ¬ p ∣ P := by
    by_contra! h
    apply size.not_ge
    apply Nat.le_of_dvd pos
    rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial N),
      Nat.prod_primeFactors_dvd_iff pos.ne', primeFactors_primorial]
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero pos.ne').mpr ⟨pr,h p pr le⟩
  obtain ⟨p,hp,le,miss⟩ := missing
  have hit : p ∣ numDerangements (p+1) := by
    have h := normalize_derangements (p+1) (by have := hp.two_le; omega)
    rw [Nat.add_sub_cancel] at h
    exact ⟨_, h.symm⟩
  have ex : ∃ i : ℕ, 1 < i ∧ p ∣ numDerangements i :=
    ⟨p+1, by have := hp.two_le; omega, hit⟩
  obtain ⟨gt,hd⟩ := Nat.find_spec ex
  have ub := Nat.find_min' ex (show 1 < p+1 ∧ p ∣ numDerangements (p+1) from
    ⟨by have := hp.two_le; omega, hit⟩)
  refine ⟨Nat.find ex, ?_, ub.trans (Nat.succ_le_succ le), p, hp, hd, ?_⟩
  · by_contra! h
    exact miss (hd.trans (Finset.dvd_prod_of_mem numDerangements
      (Finset.mem_Icc.mpr ⟨gt,h⟩)))
  · intro k hk hkn hd'
    exact Nat.find_min ex hkn ⟨hk,hd'⟩

/-- If all large primes in x are covered by y, the squarefree part
of x divides the primorial times the overlap. -/
lemma cover {n x y a : ℕ} (hx : 0 < x) (sf : Squarefree a) (ha : a ∣ x)
    (covered : ∀ p : ℕ, p.Prime → p ∣ x → n < p → p ∣ y) :
    a ≤ 4^n * Nat.gcd x y := by
  have pos := Nat.mul_pos (primorial_pos n) (Nat.gcd_pos_of_pos_left y hx)
  apply le_trans _ (Nat.mul_le_mul_right _ (primorial_le_four_pow n))
  apply Nat.le_of_dvd pos
  rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff pos.ne']
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.dvd_of_mem_primeFactors hp).trans ha
  apply (Nat.mem_primeFactors_of_ne_zero pos.ne').mpr
  refine ⟨pr, pr.dvd_mul.mpr ?_⟩
  rcases le_or_gt p n with h|h
  · exact Or.inl (pr.dvd_primorial_iff.mpr h)
  · exact Or.inr (Nat.dvd_gcd hd (covered p pr hd h))

/-- If all primes were covered, fourth powers would give
x^4 ≤ x^2 * 256^n * x, contradicting the size of x. -/
lemma escape {n x y : ℕ} (large : 256^n < x)
    (square : ∀ d : ℕ, d^2 ∣ x → d^4 ≤ x) (overlap : (Nat.gcd x y)^4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ n < p ∧ ¬ p ∣ y := by
  by_contra! h
  have pos : 0 < x := lt_trans (by positivity) large
  obtain ⟨a, d, eq, sf⟩ := Nat.sq_mul_squarefree x
  have hsq := square d ⟨a, eq.symm⟩
  have hle := cover pos sf (show a ∣ x from ⟨d^2, eq.symm.trans (mul_comm _ _)⟩) h
  have bound : a^4 ≤ 256^n * x := by
    refine (Nat.pow_le_pow_left hle 4).trans ?_
    rw [mul_pow, pow_right_comm (4:ℕ) n 4]
    exact Nat.mul_le_mul_left _ overlap
  apply lt_irrefl (x^4)
  calc
    x^4 = (d^4)^2 * a^4 := by rw [← eq, mul_pow, pow_right_comm]
    _ ≤ x^2 * (256^n * x) := Nat.mul_le_mul (Nat.pow_le_pow_left hsq _) bound
    _ < x^2 * (x * x) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right large pos) (by positivity)
    _ = x^4 := by ring

/-- After a zero the next signed residues are 1, -(k+1), (k+2)^2.
None can vanish if the next zero occurs at an index below p. -/
lemma spacing {p k n : ℕ} (hp : p.Prime) (hk : k < n) (hn : n < p)
    (left : p ∣ numDerangements k) (right : p ∣ numDerangements n) : k+3 < n := by
  let : Fact p.Prime := ⟨hp⟩
  let f (i : ℕ) := (-1 : ZMod p)^i * (numDerangements i : ZMod p)
  have step (i : ℕ) : f (i+1) = 1 - ((i : ZMod p)+1) * f i :=
    OMA.R_oeis_a242171_R1.signed_step p i
  have zero (i : ℕ) (h : p ∣ numDerangements i) : f i = 0 := by
    simp only [f, (ZMod.natCast_eq_zero_iff _ _).mpr h, mul_zero]
  have one : f (k+1) = 1 := by rw [step, zero k left, mul_zero, sub_zero]
  have two : f (k+2) = -((k+1 : ℕ) : ZMod p) := by
    rw [step (k+1), one]
    ring
  have three : f (k+3) = ((k+2 : ℕ) : ZMod p)^2 := by
    rw [step (k+2), two]
    push_cast
    ring
  have nz (i : ℕ) (hi : 0 < i) (hs : i < p) : (i : ZMod p) ≠ 0 :=
    fun h => hs.not_ge (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h := zero n right
  by_contra! hsmall
  rcases (show n = k+1 ∨ n = k+2 ∨ n = k+3 by omega) with e|e|e
  · rw [e, one] at h
    exact one_ne_zero h
  · rw [e, two] at h
    exact neg_ne_zero.mpr (nz _ (by omega) (by omega)) h
  · rw [e, three] at h
    exact pow_ne_zero _ (nz _ (by omega) (by omega)) h

lemma fresh {n p : ℕ} (hn : 1001 ≤ n) (hp : p.Prime) (hnp : n < p)
    (divides : p ∣ numDerangements n)
    (avoid : ¬ p ∣ ∏ k ∈ Finset.Ico 5 (n-3), numDerangements k / (k-1)) :
    ∀ k : ℕ, 1 < k → k < n → ¬ p ∣ numDerangements k := by
  intro k hk hkn hd
  have lower : 5 ≤ k := by
    by_contra! h
    have small : 0 < numDerangements k ∧ numDerangements k ≤ 9 := by
      interval_cases k <;> decide
    have := Nat.le_of_dvd small.1 hd
    omega
  have upper := spacing hp hkn hnp hd divides
  have norm : p ∣ numDerangements k / (k-1) := by
    have h : p ∣ (k-1) * (numDerangements k / (k-1)) := by
      rwa [normalize_derangements k (by omega)]
    exact (hp.dvd_mul.mp h).resolve_left (fun h => by
      have := Nat.le_of_dvd (show 0 < k-1 by omega) h
      omega)
  exact avoid (norm.trans (Finset.dvd_prod_of_mem
    (fun i => numDerangements i / (i-1)) (Finset.mem_Ico.mpr ⟨lower, by omega⟩)))

theorem main : H1 → H2 → OMA.R_oeis_a242171_R1.H2 := by
  intro squares overlaps
  apply OMA.R_oeis_a242171_R1.derangement_criterion.mpr
  intro n hn
  by_cases cut : n < 1001
  · exact initial.2 n hn cut
  have big := Nat.le_of_not_gt cut
  obtain ⟨p,hp,hd,hnp,avoid⟩ :=
    escape (growth (m := 3+998) (by decide) initial.1 n big) (squares n big) (overlaps n big)
  have divides : p ∣ numDerangements n := by
    have h := dvd_mul_of_dvd_right hd (n-1)
    rwa [normalize_derangements n (by omega)] at h
  exact ⟨p,hp,divides,fresh big hp hnp divides avoid⟩

end OMA.R_oeis_a242171_R1_H2_R1
