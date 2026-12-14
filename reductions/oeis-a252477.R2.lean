import OMAStatements.S_oeis_a252477

/-!
# A252477 via Legendre and two one-sided exceptions
Credit: @Ethant35

Set C = m(m+1). If the open interval between successive squares has primes
on both sides of C, they are already within 2m of one another. Legendre
gives a nonempty interval. The remaining questions arise only if all its
primes lie on one side. Then the extreme prime nearest C determines exactly
how far outside the interval we may look on the other side.

The converse below shows that all three conditions are necessary. In
particular the reduction does not assume Oppermann's two half-intervals
are both occupied.
-/

namespace OMA.R_oeis_a252477_R2

/-- Legendre's conjecture, in the same form as LegendreConjecture.legendre_conjecture. -/
def H1 : Prop :=
  ∀ n ≥ 1, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- If the first prime of the square interval is above the pronic point,
the interval of length 2m ending there reaches a prime below the lower square. -/
def H2 : Prop :=
  ∀ m q : ℕ, 2 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    (∀ t : ℕ, m ^ 2 < t → t < q → ¬ t.Prime) →
    ∃ p : ℕ, p.Prime ∧ p < m ^ 2 ∧ q ≤ p + 2 * m

/-- If the last prime of the square interval is below the pronic point,
the interval of length 2m starting there reaches a prime above the upper square. -/
def H3 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → m ^ 2 < p → p < m * (m + 1) → p.Prime →
    (∀ t : ℕ, p < t → t < (m + 1) ^ 2 → ¬ t.Prime) →
    ∃ q : ℕ, q.Prime ∧ (m + 1) ^ 2 < q ∧ q ≤ p + 2 * m

-- The next lemmas give the existing characterization by short pairs
-- straddling the pronic points.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L76-L77 (via LTS Wiki)
lemma nth_prime (n : ℕ) : (n.nth Nat.Prime).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L79-L87 (via LTS Wiki)
lemma next_le (n t : ℕ) (ht : t.Prime) (h : n.nth Nat.Prime < t) :
    (n + 1).nth Nat.Prime ≤ t := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : n < Nat.count Nat.Prime t := by
    by_contra! he
    have := hmono.monotone he
    rw [Nat.nth_count ht] at this
    exact (Nat.not_le_of_gt h) this
  exact (hmono.monotone hi).trans_eq (Nat.nth_count ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L89-L91 (via LTS Wiki)
lemma pronic_even (m : ℕ) : m * (m + 1) % 2 = 0 := by
  rw [Nat.mul_mod, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L93-L112 (via LTS Wiki)
lemma band {p : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    ∃ m : ℕ, 2 ≤ m ∧ m ^ 2 < p + m ∧ p < m * (m + 1) := by
  let k := Nat.sqrt p
  have hkl : k ^ 2 ≤ p := Nat.sqrt_le' p
  have hku : p < (k + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hk : 1 ≤ k := by
    by_contra! hu
    rw [show k = 0 by omega] at hku
    norm_num at hku
    omega
  by_cases h : p < k * (k + 1)
  · have hk2 : 2 ≤ k := by
      by_contra! hu
      rw [show k = 1 by omega] at h
      norm_num at h
      omega
    exact ⟨k, hk2, by omega, h⟩
  · have he := pronic_even k
    have htt : k * (k + 1) < p := by omega
    exact ⟨k + 1, by omega, by nlinarith, by nlinarith⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L114-L130 (via LTS Wiki)
lemma gap_iff {p q m : ℕ} (_hm : 2 ≤ m) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hpq : p < q) (hl : m ^ 2 < p + m) (hu : p < m * (m + 1)) :
    (q - p - 1) ^ 2 < 4 * p ↔ q ≤ p + 2 * m := by
  constructor
  · intro h
    by_contra! hbad
    have hg : 2 * m + 1 ≤ q - p - 1 := by omega
    nlinarith [Nat.pow_le_pow_left hg 2]
  · intro h
    have hg : q - p - 1 + 1 ≤ 2 * m := by omega
    have hpos : 0 < q - p - 1 := by omega
    have hsq := Nat.pow_le_pow_left hg 2
    have hm2 : 2 * m ≤ q - p - 1 + 1 ∨ q - p - 1 + 2 ≤ 2 * m := by omega
    rcases hm2 with ha | ha
    · have hb : 2 * m = q - p - 1 + 1 := by omega
      nlinarith
    · nlinarith [Nat.pow_le_pow_left ha 2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L133-L143 (via LTS Wiki)
lemma integer_iff (p q : ℕ) (hpq : p < q) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 ↔ (q - p - 1) ^ 2 < 4 * p := by
  have hg : ((q - p - 1 : ℕ) : ℝ) + (p : ℝ) + 1 = (q : ℝ) := by
    exact_mod_cast (show q - p - 1 + p + 1 = q by omega)
  have hs := Real.sq_sqrt (Nat.cast_nonneg p)
  have ht : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by nlinarith
  have hi : (q - p - 1) ^ 2 < 4 * p ↔
      ((q - p - 1 : ℕ) : ℝ) ^ 2 < 4 * (p : ℝ) := by norm_cast
  rw [hi, ← ht, sq_lt_sq₀ (Nat.cast_nonneg _) (by positivity),
    sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  constructor <;> intro h <;> nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L145-L164 (via LTS Wiki)
lemma from_windows
    (hw : ∀ m x : ℕ, 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
      ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧ y.Prime) (n : ℕ) :
    Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  let p := n.nth Nat.Prime
  let q := (n + 1).nth Nat.Prime
  have hp : p.Prime := nth_prime n
  have hq : q.Prime := nth_prime (n + 1)
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  apply (integer_iff p q hpq).mpr
  rcases hp.eq_two_or_odd with h | ho
  · have hy : q ≤ 3 := next_le n 3 Nat.prime_three (show p < 3 by omega)
    rw [h, show q = 3 by omega]
    decide
  have hp2 := hp.two_le
  obtain ⟨m, hm, hl, hu⟩ := band ho (by omega)
  obtain ⟨y, hy, hy', hpy⟩ := hw m (p + 1) hm (by omega) (by omega) hu
  have hqy : q ≤ y := next_le n y hpy (show p < y by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  exact (gap_iff hm ho hqo hpq hl hu).mpr (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L167-L200 (via LTS Wiki)
lemma pairs_of_andrica
    (ha : ∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
      q ≤ p + 2 * m := by
  let c := m * (m + 1)
  have hc : 3 < c := by unfold c; nlinarith
  have he : c % 2 = 0 := pronic_even m
  have hn : c ≤ (Nat.count Nat.Prime c).nth Nat.Prime :=
    Nat.le_nth_count Nat.infinite_setOfPred_prime c
  cases hcnt : Nat.count Nat.Prime c with
  | zero =>
    rw [hcnt, Nat.nth_prime_zero_eq_two] at hn
    omega
  | succ n =>
    rw [hcnt] at hn
    let p := n.nth Nat.Prime
    let q := (n + 1).nth Nat.Prime
    have hp : p.Prime := nth_prime n
    have hq : q.Prime := nth_prime (n + 1)
    have hpc : p < c := Nat.nth_lt_of_lt_count (by omega : n < Nat.count Nat.Prime c)
    have hcq : c ≤ q := hn
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    have hpo : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · have : q ≤ 3 := next_le n 3 Nat.prime_three (show p < 3 by omega)
        omega
      · exact h
    refine ⟨p, q, hp, hq, hpc, show c < q by omega, ?_⟩
    have hg := (integer_iff p q (by omega)).mp (ha n)
    by_contra! hbad
    have hlarge : 2 * m + 1 ≤ q - p - 1 := by omega
    unfold c at hpc
    nlinarith [Nat.pow_le_pow_left hlarge 2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L202-L214 (via LTS Wiki)
lemma windows_of_pairs
    (hb : ∀ m : ℕ, 2 ≤ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
        q ≤ p + 2 * m) (m x : ℕ) (hm : 2 ≤ m) (hx : x % 2 = 0)
    (hl : m ^ 2 ≤ x + m) (hu : x ≤ m * (m + 1)) :
    ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧ y.Prime := by
  obtain ⟨p, q, hp, hq, hpc, hcq, hg⟩ := hb m hm
  have hc : m * (m + 1) ≤ x + 2 * m := by nlinarith
  by_cases h : x < p
  · exact ⟨p, h, by omega, hp⟩
  · have h2 : 2 * m ≤ m ^ 2 := by nlinarith
    have hqo := hq.eq_two_or_odd
    exact ⟨q, by omega, by omega, hq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Andrica.andrica_conjecture.R2.H2.R2.lean#L246-L251 (via LTS Wiki)
theorem pronic_iff :
    (∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1) ↔
    ∀ m : ℕ, 2 ≤ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
        q ≤ p + 2 * m :=
  ⟨pairs_of_andrica, fun h => from_windows (windows_of_pairs h)⟩

/-- Separate the ordinary situation from the two possible empty halves.
Only a nonempty finite set of primes between the squares is needed here. -/
theorem pairs_of_steps (leg : H1) (below : H2) (above : H3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
      q ≤ p + 2 * m := by
  let S := (Finset.Ioo (m ^ 2) ((m + 1) ^ 2)).filter Nat.Prime
  have mem (t : ℕ) : t ∈ S ↔ (m ^ 2 < t ∧ t < (m + 1) ^ 2) ∧ t.Prime := by
    simp only [S, Finset.mem_filter, Finset.mem_Ioo]
  obtain ⟨w, hw, hw'⟩ := leg m (by omega)
  have hs : S.Nonempty := ⟨w, (mem w).mpr ⟨hw, hw'⟩⟩
  let a := S.min' hs
  let b := S.max' hs
  obtain ⟨⟨ha, ha'⟩, hpa⟩ := (mem a).mp (S.min'_mem hs)
  obtain ⟨⟨hb, hb'⟩, hpb⟩ := (mem b).mp (S.max'_mem hs)
  have hc : ¬ (m * (m + 1)).Prime := Nat.not_prime_mul (by omega) (by omega)
  have hlow : m ^ 2 < m * (m + 1) := by nlinarith
  have hhigh : m * (m + 1) < (m + 1) ^ 2 := by nlinarith
  by_cases h : m * (m + 1) < a
  · have first : ∀ t : ℕ, m ^ 2 < t → t < a → ¬ t.Prime := by
      intro t ht hta hpt
      have : a ≤ t := S.min'_le t ((mem t).mpr ⟨⟨ht, hta.trans ha'⟩, hpt⟩)
      omega
    obtain ⟨p, hp, hpm, hg⟩ := below m a hm h ha' hpa first
    exact ⟨p, a, hp, hpa, hpm.trans hlow, h, hg⟩
  by_cases h' : b < m * (m + 1)
  · have last : ∀ t : ℕ, b < t → t < (m + 1) ^ 2 → ¬ t.Prime := by
      intro t hbt ht hpt
      have : t ≤ b := S.le_max' t ((mem t).mpr ⟨⟨hb.trans hbt, ht⟩, hpt⟩)
      omega
    obtain ⟨q, hq, hmq, hg⟩ := above m b hm hb h' hpb last
    exact ⟨b, q, hpb, hq, h', hhigh.trans hmq, hg⟩
  have hne : a ≠ m * (m + 1) := fun e => hc (e ▸ hpa)
  have hne' : b ≠ m * (m + 1) := fun e => hc (e ▸ hpb)
  exact ⟨a, b, hpa, hpb, by omega, by omega, by nlinarith⟩

/-- Every short pair forces Legendre, and provides the required outside
prime if a half is empty. The pair need not consist of consecutive primes. -/
theorem steps_of_pairs
    (pairs : ∀ m : ℕ, 2 ≤ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
        q ≤ p + 2 * m) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    by_cases h : m = 1
    · subst m
      exact ⟨2, ⟨by decide, by decide⟩, Nat.prime_two⟩
    obtain ⟨p, q, hp, hq, hl, hu, hg⟩ := pairs m (by omega)
    by_cases hmp : m ^ 2 < p
    · exact ⟨p, ⟨hmp, by nlinarith⟩, hp⟩
    exact ⟨q, ⟨by nlinarith, by nlinarith⟩, hq⟩
  · intro m q hm hc _ _ first
    obtain ⟨a, b, ha, hb, hl, hu, hg⟩ := pairs m hm
    have hne : a ≠ m ^ 2 := fun e => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
      (x := m) (e ▸ ha)
    have hlo : a < m ^ 2 := by
      by_contra! h
      exact first a (by omega) (hl.trans hc) ha
    have hqb : q ≤ b := by
      by_contra! h
      exact first b (by nlinarith) h hb
    exact ⟨a, ha, hlo, hqb.trans hg⟩
  · intro m p hm _ hc _ last
    obtain ⟨a, b, ha, hb, hl, hu, hg⟩ := pairs m hm
    have hne : b ≠ (m + 1) ^ 2 := fun e => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
      (x := m + 1) (e ▸ hb)
    have hhi : (m + 1) ^ 2 < b := by
      by_contra! h
      exact last b (hc.trans hu) (by omega) hb
    have hap : a ≤ p := by
      by_contra! h
      exact last a h (by nlinarith) ha
    exact ⟨b, hb, hhi, by omega⟩

theorem andrica_iff_steps : (type_of% @OMA.S_oeis_a252477.main) ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro h
    apply steps_of_pairs
    apply pronic_iff.mp
    intro n
    exact h (n + 1) (by omega)
  · rintro ⟨leg, below, above⟩ n hn
    cases n with
    | zero => omega
    | succ k => exact pronic_iff.mpr (pairs_of_steps leg below above) k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a252477.main := by
  intro leg below above
  exact andrica_iff_steps.mpr ⟨leg, below, above⟩

end OMA.R_oeis_a252477_R2
