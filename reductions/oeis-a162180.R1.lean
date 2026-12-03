import OMAStatements.S_oeis_a162180

/-!
# A162180: isolate returns from even moduli

The next modulus is always the previous modulus plus the current divisor.
The rule therefore defines an infinite trajectory. At a return to 1 with odd
modulus, the next two divisors are 2 and 1. The remaining conditions concern
returns from even moduli, split according to whether the next modulus is prime.
-/

namespace OMA.R_oeis_a162180_R1

open OMA.S_oeis_a162180

private theorem up {m d : ℕ} (hd : d ∣ m) (hm : d < m) :
    ∃ e, AdjacentDivisors m d e := by
  classical
  have hex : ∃ e, d < e ∧ e ∣ m := ⟨m, hm, dvd_rfl⟩
  obtain ⟨hlt, hdiv⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hd, hdiv, hlt, ?_⟩
  rintro ⟨z, hz, hz1, hz2⟩
  exact Nat.find_min hex hz2 ⟨hz1, hz⟩

private theorem down {m d : ℕ} (hd : d ∣ m) (hd' : 1 < d) :
    ∃ e, 0 < e ∧ AdjacentDivisors m e d := by
  classical
  let P := fun e : ℕ => e < d ∧ e ∣ m
  have hP : P 1 := ⟨hd', one_dvd _⟩
  have hbound := Nat.le_findGreatest (P := P) (show 1 ≤ d by omega) hP
  obtain ⟨hlt, hdiv⟩ := Nat.findGreatest_spec (P := P) (show 1 ≤ d by omega) hP
  refine ⟨Nat.findGreatest P d, by omega, hdiv, hd, hlt, ?_⟩
  rintro ⟨z, hz, hz1, hz2⟩
  exact (not_le_of_gt hz1) (Nat.le_findGreatest (P := P) hz2.le ⟨hz2, hz⟩)

private theorem path_exists : ∃ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
  ∀ n : ℕ, m (n + 1) = m n + a n ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1))) := by
  classical
  let step := fun (n m d : ℕ) => sInf {e : ℕ | 0 < e ∧ DivisorStep n (m + d) d e}
  let G : ℕ → ℕ × ℕ :=
    Nat.rec (1, 1) fun n md => (md.1 + md.2, step n md.1 md.2)
  let m := fun n => (G n).1
  let a := fun n => (G n).2
  have hm (n : ℕ) : m (n + 1) = m n + a n := rfl
  have ha (n : ℕ) : a (n + 1) = step n (m n) (a n) := rfl
  have transition (n modulus divisor : ℕ) (hmod : 0 < modulus) (hdiv : 0 < divisor)
      (hdvd : divisor ∣ modulus) (hone : n % 2 = 1 → 1 < divisor) :
      0 < step n modulus divisor ∧ DivisorStep n (modulus + divisor) divisor (step n modulus divisor) := by
    have hd : divisor ∣ modulus + divisor := dvd_add hdvd dvd_rfl
    apply (Nat.sInf_mem (s := {e : ℕ | 0 < e ∧ DivisorStep n (modulus + divisor) divisor e}) :
      _ → _)
    by_cases ht : n % 2 = 0
    · obtain ⟨e, he⟩ := up hd (by omega)
      refine ⟨e, by have := he.2.2.1; omega, ?_⟩
      simpa [DivisorStep, ht] using he
    · have h' := hone (by omega)
      obtain ⟨e, he, ha⟩ := down hd h'
      exact ⟨e, he, by simpa [DivisorStep, ht] using ha⟩
  have inv (n : ℕ) : 0 < m n ∧ 0 < a n ∧ a n ∣ m n ∧ (n % 2 = 1 → 1 < a n) := by
    induction n with
    | zero =>
      change 0 < 1 ∧ 0 < 1 ∧ 1 ∣ 1 ∧ (0 % 2 = 1 → 1 < 1)
      decide
    | succ n ih =>
      obtain ⟨hmod, hdiv, hdvd, hone⟩ := ih
      have hs := transition n (m n) (a n) hmod hdiv hdvd hone
      rw [← hm, ← ha] at hs
      refine ⟨by rw [hm]; omega, hs.1, ?_, ?_⟩
      · by_cases ht : n % 2 = 0
        · exact (show AdjacentDivisors (m (n + 1)) (a n) (a (n + 1)) from
            by simpa [DivisorStep, ht] using hs.2).2.1
        · exact (show AdjacentDivisors (m (n + 1)) (a (n + 1)) (a n) from
            by simpa [DivisorStep, ht] using hs.2).1
      · intro hn
        have ht : n % 2 = 0 := by omega
        have hadj : AdjacentDivisors (m (n + 1)) (a n) (a (n + 1)) := by
          simpa [DivisorStep, ht] using hs.2
        have := hadj.2.2.1; omega
  refine ⟨m, a, rfl, rfl, fun n => ⟨hm n, ?_⟩⟩
  obtain ⟨hmod, hdiv, hdvd, hone⟩ := inv n
  simpa only [ha, hm] using (transition n (m n) (a n) hmod hdiv hdvd hone).2

private theorem path_valid {m a : ℕ → ℕ} (h : (m 0 = 1 ∧ a 0 = 1 ∧
  ∀ n : ℕ, m (n + 1) = m n + a n ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1)))) :
    ∀ n, m n < m (n + 1) ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1)) ∧
      ∀ k : ℕ, m n < k → k < m (n + 1) → ¬ ∃ d, DivisorStep n k (a n) d := by
  have hpos (n : ℕ) : 0 < a n := by
    cases n with
    | zero => simp [h.2.1]
    | succ n =>
      have hn := (h.2.2 n).2
      unfold DivisorStep at hn
      split at hn
      · have := hn.2.2.1; omega
      · have hmpos : 0 < m (n + 1) := by
          have hmmono : Monotone m := monotone_nat_of_le_succ (fun i => by rw [(h.2.2 i).1]; omega)
          have hh := hmmono (Nat.zero_le (n + 1))
          have := h.1; omega
        by_contra! ht
        have hd : a (n + 1) = 0 := by omega
        exact (Nat.ne_of_gt hmpos) (by simpa [hd] using hn.1)
  have hdiv (n : ℕ) : a n ∣ m n := by
    cases n with
    | zero => simp [h.2.1]
    | succ n =>
      have hn := (h.2.2 n).2
      unfold DivisorStep at hn
      split at hn
      · exact hn.2.1
      · exact hn.1
  intro n
  obtain ⟨hm, hs⟩ := h.2.2 n
  refine ⟨by have := hpos n; omega, hs, ?_⟩
  rintro k hlo hhi ⟨d, hd⟩
  have hk : a n ∣ k := by
    unfold DivisorStep at hd
    split at hd
    · exact hd.1
    · exact hd.2.1
  have hs : a n ∣ k - m n := Nat.dvd_sub hk (hdiv n)
  have hle := Nat.le_of_dvd (show 0 < k - m n by omega) hs
  omega

private theorem return_from_odd {m a : ℕ → ℕ} (h : (m 0 = 1 ∧ a 0 = 1 ∧
  ∀ n : ℕ, m (n + 1) = m n + a n ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1))))
    {n : ℕ} (ha : a n = 1) (hm : Odd (m n)) : a (n + 2) = 1 := by
  have hp (i : ℕ) : 0 < a i := by
    have hlt := (path_valid h i).1
    have := (h.2.2 i).1; omega
  have he : n % 2 = 0 := by
    by_contra ht
    have hn := (h.2.2 n).2
    rw [DivisorStep, if_neg ht, ha] at hn
    have := hn.2.2.1; have := hp (n + 1); omega
  have htwo : 2 ∣ m (n + 1) := by
    rw [(h.2.2 n).1, ha]
    obtain ⟨r, hr⟩ := hm
    exact ⟨r + 1, by omega⟩
  have hu : AdjacentDivisors (m (n + 1)) 1 (a (n + 1)) := by
    simpa [DivisorStep, he, ha] using (h.2.2 n).2
  have ha2 : a (n + 1) = 2 := by
    have hlo := hu.2.2.1
    by_contra! hne
    exact hu.2.2.2 ⟨2, htwo, by decide, by omega⟩
  have hd : (n + 1) % 2 ≠ 0 := by omega
  have hv : AdjacentDivisors (m (n + 2)) (a (n + 2)) 2 := by
    simpa [DivisorStep, hd, ha2] using (h.2.2 (n + 1)).2
  have := hv.2.2.1; have := hp (n + 2); omega

theorem prime_return_prefix {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) (he : Even (m n)) (hp : (m n + 1).Prime) :
    a (n + 1) = m n + 1 ∧ m (n + 2) = 2 * (m n + 1) ∧ a (n + 2) = 2 := by
  have hn : n % 2 = 0 := by
    by_contra hne
    have hstep := (h.2.2 n).2
    rw [DivisorStep, if_neg hne, ha] at hstep
    have hzero : a (n + 1) = 0 := by have := hstep.2.2.1; omega
    have hmod : m (n + 1) ≠ 0 := by rw [(h.2.2 n).1, ha]; omega
    exact hmod (by simpa [hzero] using hstep.1)
  have hm1 : m (n + 1) = m n + 1 := by rw [(h.2.2 n).1, ha]
  have hu : AdjacentDivisors (m n + 1) 1 (a (n + 1)) := by
    simpa [DivisorStep, hn, ha, hm1] using (h.2.2 n).2
  have ha1 : a (n + 1) = m n + 1 :=
    ((Nat.dvd_prime hp).mp hu.2.1).resolve_left (ne_of_gt hu.2.2.1)
  have hm2 : m (n + 2) = 2 * (m n + 1) := by
    rw [(h.2.2 (n + 1)).1, hm1, ha1]
    omega
  have hn1 : (n + 1) % 2 ≠ 0 := by omega
  have hd : AdjacentDivisors (2 * (m n + 1)) (a (n + 2)) (m n + 1) := by
    simpa [DivisorStep, hn1, hm2, ha1] using (h.2.2 (n + 1)).2
  have ht : 2 < m n + 1 := by
    obtain ⟨k, hk⟩ := he
    have := hp.two_le
    omega
  have hge : 2 ≤ a (n + 2) := by
    by_contra! hlt
    exact hd.2.2.2 ⟨2, dvd_mul_right _ _, hlt, ht⟩
  have hle : a (n + 2) ≤ 2 := by
    obtain ⟨k, hk⟩ := hd.1
    have hpdiv : m n + 1 ∣ a (n + 2) * k := hk ▸ dvd_mul_left _ _
    have hk' : m n + 1 ∣ k := (hp.dvd_mul.mp hpdiv).resolve_left
      (fun hh => (not_le_of_gt hd.2.2.1) (Nat.le_of_dvd (by omega) hh))
    obtain ⟨r, hr⟩ := hk'
    have hcancel : 2 = a (n + 2) * r := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m n + 1)
      calc
        2 * (m n + 1) = a (n + 2) * k := hk
        _ = (a (n + 2) * r) * (m n + 1) := by rw [hr]; ac_rfl
    exact Nat.le_of_dvd (by decide) ⟨r, hcancel⟩
  exact ⟨ha1, hm2, le_antisymm hle hge⟩

private theorem step_unique {n m d e f : ℕ} (he : DivisorStep n m d e)
    (hf : DivisorStep n m d f) : e = f := by
  by_cases hn : n % 2 = 0
  · simp only [DivisorStep, if_pos hn] at he hf
    rcases lt_trichotomy e f with h | h | h
    · exact (hf.2.2.2 ⟨e, he.2.1, he.2.2.1, h⟩).elim
    · exact h
    · exact (he.2.2.2 ⟨f, hf.2.1, hf.2.2.1, h⟩).elim
  · simp only [DivisorStep, if_neg hn] at he hf
    rcases lt_trichotomy e f with h | h | h
    · exact (he.2.2.2 ⟨f, hf.1, h, hf.2.2.1⟩).elim
    · exact h
    · exact (hf.2.2.2 ⟨e, he.1, h, he.2.2.1⟩).elim

private theorem greedy_unique {m a m' a' : ℕ → ℕ} (h : (m 0 = 1 ∧ a 0 = 1 ∧
  ∀ n : ℕ, m (n + 1) = m n + a n ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1))))
    (hm' : m' 0 = 1) (ha' : a' 0 = 1)
    (hv' : ∀ n, m' n < m' (n + 1) ∧ DivisorStep n (m' (n + 1)) (a' n) (a' (n + 1)) ∧
      ∀ k : ℕ, m' n < k → k < m' (n + 1) → ¬ ∃ d, DivisorStep n k (a' n) d) :
    ∀ n, m n = m' n ∧ a n = a' n := by
  intro n
  induction n with
  | zero => exact ⟨h.1.trans hm'.symm, h.2.1.trans ha'.symm⟩
  | succ n ih =>
    obtain ⟨hm, ha⟩ := ih
    obtain ⟨hml, hd, hmin⟩ := path_valid h n
    obtain ⟨hml', hd', hmin'⟩ := hv' n
    have hs : m (n + 1) = m' (n + 1) := by
      rcases lt_trichotomy (m (n + 1)) (m' (n + 1)) with hlt | heq | hlt
      · exact (hmin' _ (hm ▸ hml) hlt ⟨a (n + 1), ha ▸ hd⟩).elim
      · exact heq
      · exact (hmin _ (hm.symm ▸ hml') hlt ⟨a' (n + 1), ha.symm ▸ hd'⟩).elim
    exact ⟨hs, step_unique (hs ▸ ha ▸ hd) hd'⟩

def H1 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) → ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime →
    ∃ j : ℕ, n < j ∧ a j = 1

def H2 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) → ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime →
    ∃ j : ℕ, n < j ∧ a j = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162180.main := by
  intro h1 h2
  obtain ⟨m, a, h⟩ := path_exists
  refine ⟨m, a, h.1, h.2.1, path_valid h, ?_⟩
  have later (n : ℕ) (ha : a n = 1) : ∃ j : ℕ, n < j ∧ a j = 1 := by
    rcases Nat.even_or_odd (m n) with he | ho
    · by_cases hp : (m n + 1).Prime
      · exact h1 m a h n ha he hp
      · exact h2 m a h n ha he hp
    · exact ⟨n + 2, by omega, return_from_odd h ha ho⟩
  intro N
  induction N with
  | zero => exact later 0 h.2.1
  | succ N ih =>
    obtain ⟨j, hj, ha⟩ := ih
    obtain ⟨k, hk, hb⟩ := later j ha
    exact ⟨k, by omega, hb⟩

theorem converse (hmain : type_of% @OMA.S_oeis_a162180.main) : H1 ∧ H2 := by
  obtain ⟨m', a', hm', ha', hv', hr'⟩ := hmain
  have every (m a : ℕ → ℕ) (h : (m 0 = 1 ∧ a 0 = 1 ∧
  ∀ n : ℕ, m (n + 1) = m n + a n ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1)))) (n : ℕ) : ∃ j : ℕ, n < j ∧ a j = 1 := by
    obtain ⟨j, hj, ha⟩ := hr' n
    exact ⟨j, hj, (greedy_unique h hm' ha' hv' j).2.trans ha⟩
  exact ⟨fun m a h n _ _ _ => every m a h n, fun m a h n _ _ _ => every m a h n⟩

end OMA.R_oeis_a162180_R1
