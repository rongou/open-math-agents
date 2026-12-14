import OMAStatements.S_arxiv_2004_14000

open OMA.S_arxiv_2004_14000

private lemma q1 (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)

private lemma T2 (j : ℕ) : 2 * T j = j * (j + 1) := q1 j

private lemma q2 (n k : ℕ) : 2 * addSeq n k = (k + 1) * (2 * n + k) := by
  unfold addSeq
  have := q1 k
  nlinarith

private lemma q3 (P : ℕ → Prop) (h : ∃ k, P k) :
    ∃ k, IsLeast {k | P k} k ∧ ∀ j, P j → k ≤ j := by
  classical
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj => Nat.find_min' h hj⟩,
    fun j hj => Nat.find_min' h hj⟩

private lemma q4 : ∀ k : ℕ, ¬ AStops 2 k := by
  intro k ⟨_, hd⟩
  have h2 : (k + 3) ∣ 2 * addSeq 2 k := by
    rw [show k + 3 = 2 + k + 1 by ring]; exact Dvd.dvd.mul_left hd 2
  rw [q2] at h2
  have h3 : (k + 3) ∣ (k + 3) * (k + 2) := dvd_mul_right _ _
  have h4 : (k + 3) ∣ (k + 3) * (k + 2) - (k + 1) * (2 * 2 + k) := Nat.dvd_sub h3 h2
  have e : (k + 3) * (k + 2) = (k + 1) * (2 * 2 + k) + 2 := by ring
  rw [e, Nat.add_sub_cancel_left] at h4
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private lemma q5 (m : ℕ) : AStops (m + 3) ((m + 3) ^ 2 - 2 * (m + 3) - 1) := by
  have hk : (m + 3) ^ 2 - 2 * (m + 3) - 1 = m ^ 2 + 4 * m + 2 := by
    have : (m + 3) ^ 2 = m ^ 2 + 4 * m + 2 + 2 * (m + 3) + 1 := by ring
    omega
  rw [hk]
  refine ⟨by positivity, ?_⟩
  refine ⟨(m + 1) * (m + 2) / 2 + (m + 1), ?_⟩
  have h1 := q1 (m + 1)
  have h2 := q2 (m + 3) (m ^ 2 + 4 * m + 2)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  rw [h2]
  have e : 2 * ((m + 3 + (m ^ 2 + 4 * m + 2) + 1) * ((m + 1) * (m + 2) / 2 + (m + 1))) =
      (m + 3 + (m ^ 2 + 4 * m + 2) + 1) * (2 * ((m + 1) * (m + 1 + 1) / 2)) +
      (m + 3 + (m ^ 2 + 4 * m + 2) + 1) * (2 * (m + 1)) := by ring_nf
  rw [e, h1]
  ring

private lemma q6 : ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, IsLeast {k | AStops n k} k ∧
    k ≤ n ^ 2 - 2 * n - 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨k, hk, hmin⟩ := q3 (AStops (m + 3)) ⟨_, q5 m⟩
  exact ⟨k, hk, hmin _ (q5 m)⟩

private lemma q7 : ∀ n k m : ℕ, T n + T k = T m → m ≤ n + k ∧ (m = n + k ↔ n = 0 ∨ k = 0) := by
  intro n k m h
  have h' : n * (n + 1) + k * (k + 1) = m * (m + 1) := by
    have := T2 n; have := T2 k; have := T2 m; omega
  have hle : m ≤ n + k := by
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨hle, ?_, ?_⟩
  · intro hm
    subst hm
    have : n * k = 0 := by nlinarith
    rcases Nat.mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h0 | h0)
    · subst h0
      simp at h'
      rcases lt_trichotomy m k with hlt | heq | hgt
      · nlinarith
      · omega
      · nlinarith
    · subst h0
      simp at h'
      rcases lt_trichotomy m n with hlt | heq | hgt
      · nlinarith
      · omega
      · nlinarith

/-- `addSeq n k = q * (n + k + 1)` is equivalent to the triangular identity
`T (n-1) + T q = T (n + k - q)`, written without subtraction. -/
private lemma q8 (n k q m : ℕ) (hn : 1 ≤ n) (hm : m + q = n + k) :
    (2 * addSeq n k = 2 * (q * (n + k + 1))) ↔
      ((n - 1) * (n - 1 + 1) + q * (q + 1) = m * (m + 1)) := by
  rw [q2]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · intro h
    zify at h hm ⊢
    have hm' : (m : ℤ) = n' + 1 + k - q := by linarith
    rw [hm']
    linear_combination (-1 : ℤ) * h
  · intro h
    zify at h hm ⊢
    have hm' : (m : ℤ) = n' + 1 + k - q := by linarith
    rw [hm'] at h
    linear_combination (-1 : ℤ) * h

private lemma q9 : ∀ n k : ℕ, 3 ≤ n → IsLeast {k | AStops n k} k →
    IsLeast {q | XiProp (n - 1) q} (addSeq n k / (n + k + 1)) ∧
    T (n - 1) + T (addSeq n k / (n + k + 1)) = T (n + k - addSeq n k / (n + k + 1)) := by
  intro n k hn ⟨⟨hk0, hdvd⟩, hmin⟩
  obtain ⟨q, hq⟩ := hdvd
  have hqd : addSeq n k / (n + k + 1) = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
  rw [hqd]
  have h2p := q2 n k
  rw [hq] at h2p
  -- q ≤ n + k
  have hqle : q ≤ n + k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hident : (n - 1) * (n - 1 + 1) + q * (q + 1) = (n + k - q) * (n + k - q + 1) := by
    refine (q8 n k q (n + k - q) (by omega) (by omega)).mp ?_
    rw [q2, ← h2p]; ring
  have hT : T (n - 1) + T q = T (n + k - q) := by
    have a := T2 (n - 1); have b := T2 q; have c := T2 (n + k - q)
    omega
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      have : 0 < (k + 1) * (2 * n + k) := by positivity
      omega
    · exact h
  refine ⟨⟨⟨hq0, _, hT⟩, ?_⟩, hT⟩
  rintro q' ⟨hq'0, m', hm'⟩
  -- m' ≥ n
  have hm2 : (n - 1) * (n - 1 + 1) + q' * (q' + 1) = m' * (m' + 1) := by
    have a := T2 (n - 1); have b := T2 q'; have c := T2 m'
    omega
  have hmn : n ≤ m' := by
    by_contra hc
    push Not at hc
    have : m' ≤ n - 1 := by omega
    have : m' * (m' + 1) ≤ (n - 1) * (n - 1 + 1) := Nat.mul_le_mul this (by omega)
    have : 0 < q' * (q' + 1) := by positivity
    omega
  set k' := q' + m' - n with hk'
  have hAk' : AStops n k' := by
    refine ⟨by omega, q', ?_⟩
    have := (q8 n k' q' m' (by omega) (by omega)).mpr hm2
    rw [mul_comm (n + k' + 1)]; omega
  have hkk : k ≤ k' := hmin hAk'
  have h2p' := q2 n k'
  have hp' : 2 * addSeq n k' = 2 * (q' * (n + k' + 1)) :=
    (q8 n k' q' m' (by omega) (by omega)).mpr hm2
  rw [h2p'] at hp'
  by_contra hc
  push Not at hc
  -- monotonicity of q in k
  zify at hp' h2p hkk hc
  nlinarith [mul_le_mul_of_nonneg_left (show ((k : ℤ)) ≤ k' from hkk)
    (show (0 : ℤ) ≤ 2 * q' + 1 by positivity)]

private lemma q10 (n k : ℕ) :
    (n + k + 1) ∣ mulSeq n k ↔ (n + k + 1) ∣ (k + 1).factorial := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hn : ((n : ℕ) : ZMod (n + k + 1)) = -((k + 1 : ℕ) : ZMod (n + k + 1)) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨1, by ring⟩
  have hprod : ((mulSeq n k : ℕ) : ZMod (n + k + 1)) =
      (-1) ^ (k + 1) * (((k + 1).factorial : ℕ) : ZMod (n + k + 1)) := by
    unfold mulSeq
    push_cast
    rw [hn]
    have e1 : ∏ i ∈ Finset.range (k + 1), (-((k + 1 : ℕ) : ZMod (n + k + 1)) + (i : ZMod _)) =
        ∏ i ∈ Finset.range (k + 1), (-1) * (((k + 1 - 1 - i : ℕ) + 1 : ℕ) : ZMod (n + k + 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have : (k + 1 - 1 - i : ℕ) + 1 + i = k + 1 := by omega
      have h' : (((k + 1 - 1 - i : ℕ) + 1 : ℕ) : ZMod (n + k + 1)) + (i : ZMod _) =
          ((k + 1 : ℕ) : ZMod _) := by rw [← Nat.cast_add, this]
      linear_combination h'
    rw [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [Finset.prod_range_reflect (fun j => (((j + 1 : ℕ)) : ZMod (n + k + 1))) (k + 1)]
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  rw [hprod]
  constructor
  · intro h
    have hu : IsUnit ((-1 : ZMod (n + k + 1)) ^ (k + 1)) := (isUnit_neg_one).pow _
    exact (hu.mul_right_eq_zero).mp h
  · intro h
    rw [h, mul_zero]

private lemma q11 (n j : ℕ) (hn : 1 ≤ n) : BStops n j ↔ BetaProp n (j + 1) := by
  unfold BStops BetaProp
  rw [show n + (j + 1) = n + j + 1 by ring, q10]
  constructor
  · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨_, h⟩
    refine ⟨?_, h⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      simp at h
      omega
    · exact h0

private lemma q12 : ∀ n k : ℕ, 1 ≤ n →
    (IsLeast {k | BStops n k} k ↔ IsLeast {κ | BetaProp n κ} (k + 1)) := by
  intro n k hn
  constructor
  · rintro ⟨hk, hmin⟩
    refine ⟨(q11 n k hn).mp hk, ?_⟩
    rintro κ hκ
    obtain ⟨j, rfl⟩ : ∃ j, κ = j + 1 := ⟨κ - 1, by have := hκ.1; omega⟩
    have := hmin ((q11 n j hn).mpr hκ)
    omega
  · rintro ⟨hk, hmin⟩
    refine ⟨(q11 n k hn).mpr hk, ?_⟩
    rintro j hj
    have := hmin ((q11 n j hn).mp hj)
    omega

private lemma q13 (m : ℕ) : BStops (m + 3) (m + 3 - 1) := by
  refine ⟨by omega, ?_⟩
  have e : m + 3 - 1 = m + 2 := by omega
  rw [e]
  unfold mulSeq
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (m + 2 + 1) := by
    intro x hx; simp at hx; simp; omega
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun i => m + 3 + i) hsub
  simp at h1
  refine dvd_trans ?_ h1
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self (m + 4)
  refine ⟨c, ?_⟩
  have : (m + 3 + 1) * (m + 3 + 2) = c + c := by rw [← hc]
  nlinarith

private lemma q14 : ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, IsLeast {k | BStops n k} k ∧ k ≤ n - 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨k, hk, hmin⟩ := q3 (BStops (m + 3)) ⟨_, q13 m⟩
  exact ⟨k, hk, hmin _ (q13 m)⟩

private lemma q15 : type_of% @OMA.S_arxiv_2004_14000.main :=
  ⟨q4, q6, q7, q9, q12, q14⟩


theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14000.main :=
  q15
