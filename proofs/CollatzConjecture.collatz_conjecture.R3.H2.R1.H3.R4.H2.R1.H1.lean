import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H1
-- (Mazur Dyadic Window-to-Shell Compression and Seed-Lift Theorem)
-- Credit: @Twalways

/-!
# Proof of Dyadic Window-to-Shell Compression and Seed-Lift Theorem

Given an odd seed `M` with a valid forward Syracuse trajectory `w0` to `b` (`b % 6 = 5`) and a
bounded-width source family `S ⊆ [2^(j-W), 2^j)` reaching `M` of total critical weight `>= 1/c`
at every `j >= k1`:

1. **Seed concatenation**: at `j = k - 12`, every `m ∈ S` has a non-empty valid Syracuse word
   `wb m = w m ++ w0 = e :: rest` reaching `b` with weight `ω(wb m) = ω(w m) * ω(w0)`.
2. **Non-3-divisible pivot**: stepping forward once to `m1 = (3*m + 1) / 2^e` produces an odd
   integer `m1` with `3 ∤ m1` and `1024 * m1 ≤ 2^(k-1)` (exact cancellation of `2^e` in weight).
3. **Constructive 2-step shell landing**: every odd `m1` with `3 ∤ m1` and `1024 * m1 ≤ 2^(k-1)`
   (`k >= 12`) has a 1-step or 2-step inverse Syracuse ancestor `x ∈ [2^(k-1), 2^k)` via `u`
   with `2 ^ u.sum * m1 ≤ 16 * x` and `m1 ∈ {accStep x, accStep (accStep x)}`.
4. **Fiberwise collision bound**: each `x ∈ [2^(k-1), 2^k)` has at most `2 * (W + 1)` preimages
   `m ∈ S`. Selecting the max-weight preimage per fiber yields `S' ⊆ [2^(k-1), 2^k)` with total
   critical weight `>= 1 / (2 * (W + 1) * 2^(16 + W) * 2^(w0.sum) * c)`.
-/

open CollatzConjecture

def syrStep (acc : ℕ × Bool) (e : ℕ) : ℕ × Bool :=
  if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
  then ((3 * acc.1 + 1) / 2 ^ e, true)
  else (0, false)

def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

def accStep (x : ℕ) : ℕ := oddPart (3 * x + 1)

def wordWeight (l : List ℕ) : ℚ :=
  ((3 ^ l.length : ℕ) : ℚ) / ((2 ^ l.sum : ℕ) : ℚ)

lemma wordWeight_nonneg (l : List ℕ) : 0 ≤ wordWeight l := by
  unfold wordWeight; positivity

lemma wordWeight_append (l1 l2 : List ℕ) :
    wordWeight (l1 ++ l2) = wordWeight l1 * wordWeight l2 := by
  unfold wordWeight
  simp only [List.length_append, List.sum_append, pow_add, Nat.cast_mul]
  ring

lemma oddPart_of_odd {y : ℕ} (hy : y % 2 = 1) : oddPart y = y := by
  cases y with
  | zero => omega
  | succ n =>
    conv_lhs => unfold oddPart
    have hne : (n + 1) % 2 ≠ 0 := by omega
    simp [hne]

lemma oddPart_two_pow_mul : ∀ e y : ℕ, y % 2 = 1 → oddPart (2 ^ e * y) = y
  | 0, y, hy => by simpa using oddPart_of_odd hy
  | e + 1, y, hy => by
    have hpos : 0 < 2 ^ (e + 1) * y := Nat.mul_pos (by positivity) (by omega)
    have hev : (2 ^ (e + 1) * y) % 2 = 0 := by grind
    have hdiv : (2 ^ (e + 1) * y) / 2 = 2 ^ e * y := by rw [pow_succ', mul_assoc]; omega
    cases h : 2 ^ (e + 1) * y with
    | zero => omega
    | succ n =>
      conv_lhs => unfold oddPart
      rw [← h, if_pos hev, hdiv]
      exact oddPart_two_pow_mul e y hy

lemma accStep_of_eq {x y e : ℕ} (hy : y % 2 = 1) (heq : 3 * x + 1 = 2 ^ e * y) :
    accStep x = y := by
  unfold accStep
  rw [heq]
  exact oddPart_two_pow_mul e y hy

lemma syrStep_foldl_false (l : List ℕ) (a : ℕ) :
    (l.foldl syrStep (a, false)).2 = false := by
  induction l generalizing a with
  | nil => rfl
  | cons e es ih =>
    simp [syrStep]
    exact ih 0

lemma syrStep_foldl_append {l1 l2 : List ℕ} {m mid b : ℕ}
    (h1 : l1.foldl syrStep (m, true) = (mid, true))
    (h2 : l2.foldl syrStep (mid, true) = (b, true)) :
    (l1 ++ l2).foldl syrStep (m, true) = (b, true) := by
  rw [List.foldl_append, h1, h2]

lemma syrStep_foldl_cons_spec {e : ℕ} {es : List ℕ} {m b : ℕ}
    (h : (e :: es).foldl syrStep (m, true) = (b, true)) :
    m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1) ∧
      es.foldl syrStep ((3 * m + 1) / 2 ^ e, true) = (b, true) := by
  simp only [List.foldl_cons] at h
  by_cases hc : m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1)
  · have hs : syrStep (m, true) e = ((3 * m + 1) / 2 ^ e, true) := by simp [syrStep, hc]
    rw [hs] at h
    exact ⟨hc.1, hc.2.1, hc.2.2, h⟩
  · have hs : syrStep (m, true) e = (0, false) := by simp [syrStep, hc]
    rw [hs] at h
    have hf := syrStep_foldl_false es 0
    rw [h] at hf
    simp at hf

lemma syrStep_foldl_odd_start (l : List ℕ) {m b : ℕ} (hb : b % 2 = 1)
    (h : l.foldl syrStep (m, true) = (b, true)) : m % 2 = 1 := by
  cases l with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h
    omega
  | cons e es =>
    exact (syrStep_foldl_cons_spec h).1

lemma invStep_syrStep {x y e : ℕ} (he : 1 ≤ e) (heq : 3 * x + 1 = 2 ^ e * y) :
    syrStep (x, true) e = (y, true) := by
  have h2dvd : 2 ∣ 2 ^ e * y := by grind
  have hx : x % 2 = 1 := by omega
  have hdvd : 2 ^ e ∣ (3 * x + 1) := ⟨y, heq⟩
  have hdiv : (3 * x + 1) / 2 ^ e = y := by aesop
  simp [syrStep, hx, he, hdvd, hdiv]

lemma two_pow_add_two_mod3 (e : ℕ) : 2 ^ (e + 2) % 3 = 2 ^ e % 3 := by grind

lemma two_pow_mul_mod3_of_parity (m1 e : ℕ) (_hm : m1 % 3 ≠ 0)
    (hpar : (m1 % 3 = 1 ∧ e % 2 = 0) ∨ (m1 % 3 = 2 ∧ e % 2 = 1)) :
    (2 ^ e * m1) % 3 = 1 := by
  have hpow : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      split_ifs at ih ⊢ <;> omega
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp_all [Nat.mul_mod]
  · simp_all [Nat.mul_mod]

lemma exists_e1_mod3 (m1 r : ℕ) (hm : m1 % 3 ≠ 0) (hr : r = 1 ∨ r = 2) :
    ∃ e1 : ℕ, 5 ≤ e1 ∧ e1 ≤ 10 ∧
      ((m1 % 3 = 1 ∧ e1 % 2 = 0) ∨ (m1 % 3 = 2 ∧ e1 % 2 = 1)) ∧
      (2 ^ e1 * m1) % 3 = 1 ∧ ((2 ^ e1 * m1 - 1) / 3) % 3 = r := by
  have hm9 : m1 % 9 = 1 ∨ m1 % 9 = 2 ∨ m1 % 9 = 4 ∨ m1 % 9 = 5 ∨ m1 % 9 = 7 ∨ m1 % 9 = 8 := by
    omega
  rcases hm9 with h | h | h | h | h | h <;> rcases hr with rfl | rfl
  · exact ⟨8, by omega, by omega, Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨10, by omega, by omega, Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨7, by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨9, by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨6, by omega, by omega, Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨8, by omega, by omega, Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨9, by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨5, by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨10, by omega, by omega, Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨6, by omega, by omega, Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨5, by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  · exact ⟨7, by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩

/-- Constructive 2-step shell-landing theorem: every odd `m1` with `3 ∤ m1` and
`1024 * m1 ≤ 2 ^ (k - 1)` (`k ≥ 12`) has a 1-step or 2-step inverse Syracuse ancestor
`x ∈ [2^(k-1), 2^k)` with `2 ^ u.sum * m1 ≤ 16 * x`. -/
lemma exists_shell_ancestor {k m1 : ℕ} (hk : 12 ≤ k)
    (hm1_pos : 1 ≤ m1) (hm1_odd : m1 % 2 = 1) (hm1_nd3 : m1 % 3 ≠ 0)
    (hm1_small : 1024 * m1 ≤ 2 ^ (k - 1)) :
    ∃ (u : List ℕ) (x : ℕ),
      2 ^ (k - 1) ≤ x ∧ x < 2 ^ k ∧
      u.foldl syrStep (x, true) = (m1, true) ∧
      (m1 = accStep x ∨ m1 = accStep (accStep x)) ∧
      2 ^ u.sum * m1 ≤ 16 * x := by
  classical
  set H : ℕ := 2 ^ (k - 1) with hH_def
  have h2H : 2 ^ k = 2 * H := by
    rw [hH_def]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  let base : ℕ := if m1 % 3 = 1 then 2 else 1
  have hbase_par : (m1 % 3 = 1 ∧ base % 2 = 0) ∨ (m1 % 3 = 2 ∧ base % 2 = 1) := by grind
  have hex : ∃ t : ℕ, 3 * H ≤ 2 * (2 ^ (base + 2 * t) * m1) := by
    refine ⟨k, ?_⟩
    have hpow : 2 ^ (k + 1) ≤ 2 ^ (base + 2 * k) :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [base]; split_ifs <;> omega)
    have h2k1 : 2 ^ (k + 1) = 4 * H := by omega
    nlinarith
  let t0 : ℕ := Nat.find hex
  have ht0_spec : 3 * H ≤ 2 * (2 ^ (base + 2 * t0) * m1) := Nat.find_spec hex
  set e0 : ℕ := base + 2 * t0 with he0_def
  have he0_ge11 : 11 ≤ e0 := by
    by_contra hlt
    have hle10 : e0 ≤ 10 := by omega
    have hpow : 2 ^ e0 ≤ 1024 := by
      calc 2 ^ e0 ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hle10
        _ = 1024 := by norm_num
    nlinarith
  have ht0_pos : 1 ≤ t0 := by grind
  have ht0_prev : 2 * (2 ^ (base + 2 * (t0 - 1)) * m1) < 3 * H :=
    Nat.lt_of_not_le (Nat.find_min hex (by omega : t0 - 1 < t0))
  have he0_upper : 2 ^ e0 * m1 < 6 * H := by
    have hsplit : 2 ^ e0 = 4 * 2 ^ (base + 2 * (t0 - 1)) := by
      rw [he0_def, show base + 2 * t0 = (base + 2 * (t0 - 1)) + 2 by omega, pow_add]; ring
    nlinarith
  have he0_par : (m1 % 3 = 1 ∧ e0 % 2 = 0) ∨ (m1 % 3 = 2 ∧ e0 % 2 = 1) := by omega
  have he0_mod3 : (2 ^ e0 * m1) % 3 = 1 := two_pow_mul_mod3_of_parity m1 e0 hm1_nd3 he0_par
  -- Case 1: 1-step landing
  by_cases hcase1 : 3 * H < 2 ^ e0 * m1
  · let x : ℕ := (2 ^ e0 * m1 - 1) / 3
    have hx_eq : 3 * x + 1 = 2 ^ e0 * m1 := by omega
    have hx_lo : H ≤ x := by omega
    have hx_hi : x < 2 * H := by omega
    refine ⟨[e0], x, hx_lo, by rw [h2H]; exact hx_hi, ?_, Or.inl (accStep_of_eq hm1_odd hx_eq).symm, ?_⟩
    · simp only [List.foldl_cons, List.foldl_nil]
      exact invStep_syrStep (by omega) hx_eq
    · grind
  -- Case 2: 2-step landing (3/2 * H ≤ 2^e0 * m1 ≤ 3 * H)
  · have hcase2_ub : 2 ^ e0 * m1 ≤ 3 * H := by omega
    by_cases hsub : 4 * (2 ^ e0 * m1) ≤ 9 * H
    · -- Subcase 2b: e1 + e2 = e0 + 3, m2 % 3 = 2, e2 odd
      obtain ⟨e1, he1_lo, he1_hi, he1_par, he1_mod3, hm2_mod3⟩ :=
        exists_e1_mod3 m1 2 hm1_nd3 (Or.inr rfl)
      let m2 : ℕ := (2 ^ e1 * m1 - 1) / 3
      have hm2_eq : 3 * m2 + 1 = 2 ^ e1 * m1 := by omega
      have hm2_odd : m2 % 2 = 1 := by grind
      let e2 : ℕ := e0 + 3 - e1
      have he2_odd : e2 % 2 = 1 := by omega
      have hm2_mod3' : (2 ^ e2 * m2) % 3 = 1 :=
        two_pow_mul_mod3_of_parity m2 e2 (by omega) (Or.inr ⟨hm2_mod3, he2_odd⟩)
      have h3m2 : 3 * (2 ^ e2 * m2) + 2 ^ e2 = 2 ^ (e0 + 3) * m1 := by
        calc 3 * (2 ^ e2 * m2) + 2 ^ e2 = 2 ^ e2 * (3 * m2 + 1) := by ring
          _ = 2 ^ e2 * (2 ^ e1 * m1) := by rw [hm2_eq]
          _ = (2 ^ e2 * 2 ^ e1) * m1 := by ring
          _ = 2 ^ (e2 + e1) * m1 := by rw [← pow_add]
          _ = 2 ^ (e0 + 3) * m1 := by rw [show e2 + e1 = e0 + 3 by omega]
      have h2e03 : 2 ^ (e0 + 3) * m1 = 8 * (2 ^ e0 * m1) := by rw [pow_add]; ring
      have h2e2_leH : 4 * 2 ^ e2 ≤ 2 ^ e0 * m1 := by
        have h1 : 4 * 2 ^ e2 ≤ 2 ^ e0 := by
          calc 4 * 2 ^ e2 = 2 ^ (e2 + 2) := by rw [pow_add]; ring
            _ ≤ 2 ^ e0 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have h2e2_pos : 1 ≤ 2 ^ e2 := Nat.one_le_two_pow
      let x : ℕ := (2 ^ e2 * m2 - 1) / 3
      have hx_eq : 3 * x + 1 = 2 ^ e2 * m2 := by omega
      have hx_lo : H ≤ x := by omega
      have hx_hi : x < 2 * H := by omega
      have hstep1 : accStep x = m2 := accStep_of_eq hm2_odd hx_eq
      have hstep2 : accStep m2 = m1 := accStep_of_eq hm1_odd hm2_eq
      refine ⟨[e2, e1], x, hx_lo, by rw [h2H]; exact hx_hi, ?_, Or.inr (by rw [hstep1, hstep2]), ?_⟩
      · simp only [List.foldl_cons, List.foldl_nil]
        rw [invStep_syrStep (by omega) hx_eq, invStep_syrStep (by omega) hm2_eq]
      · grind
    · -- Subcase 2a: 9 * H < 4 * (2^e0 * m1) ≤ 12 * H; e1 + e2 = e0 + 2, m2 % 3 = 1, e2 even
      obtain ⟨e1, he1_lo, he1_hi, he1_par, he1_mod3, hm2_mod3⟩ :=
        exists_e1_mod3 m1 1 hm1_nd3 (Or.inl rfl)
      let m2 : ℕ := (2 ^ e1 * m1 - 1) / 3
      have hm2_eq : 3 * m2 + 1 = 2 ^ e1 * m1 := by omega
      have hm2_odd : m2 % 2 = 1 := by grind
      let e2 : ℕ := e0 + 2 - e1
      have he2_even : e2 % 2 = 0 := by omega
      have hm2_mod3' : (2 ^ e2 * m2) % 3 = 1 :=
        two_pow_mul_mod3_of_parity m2 e2 (by omega) (Or.inl ⟨hm2_mod3, he2_even⟩)
      have h3m2 : 3 * (2 ^ e2 * m2) + 2 ^ e2 = 2 ^ (e0 + 2) * m1 := by
        calc 3 * (2 ^ e2 * m2) + 2 ^ e2 = 2 ^ e2 * (3 * m2 + 1) := by ring
          _ = 2 ^ e2 * (2 ^ e1 * m1) := by rw [hm2_eq]
          _ = (2 ^ e2 * 2 ^ e1) * m1 := by ring
          _ = 2 ^ (e2 + e1) * m1 := by rw [← pow_add]
          _ = 2 ^ (e0 + 2) * m1 := by rw [show e2 + e1 = e0 + 2 by omega]
      have h2e02 : 2 ^ (e0 + 2) * m1 = 4 * (2 ^ e0 * m1) := by rw [pow_add]; ring
      have hgap : 9 * H + 2 ^ e2 < 2 ^ (e0 + 2) * m1 := by
        by_cases hle : e0 + 2 ≤ k - 1
        · have hdvd : 2 ^ (e0 + 2) ∣ H := by
            rw [hH_def]
            exact Nat.pow_dvd_pow 2 hle
          obtain ⟨q, hq⟩ := hdvd
          have hltq : 9 * q < m1 := by
            have hlt' : 2 ^ (e0 + 2) * (9 * q) < 2 ^ (e0 + 2) * m1 := by
              have : 9 * (2 ^ (e0 + 2) * q) < 2 ^ (e0 + 2) * m1 := by omega
              grind
            exact Nat.lt_of_mul_lt_mul_left hlt'
          have hstep : 9 * H + 2 ^ (e0 + 2) ≤ 2 ^ (e0 + 2) * m1 := by
            rw [hq]
            calc 9 * (2 ^ (e0 + 2) * q) + 2 ^ (e0 + 2)
                = 2 ^ (e0 + 2) * (9 * q + 1) := by ring
              _ ≤ 2 ^ (e0 + 2) * m1 := Nat.mul_le_mul_left _ (by omega)
          have h2e2_lt : 2 ^ e2 < 2 ^ (e0 + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        · have he0_big : k - 2 ≤ e0 := by omega
          have hm1_le6 : m1 ≤ 6 := by
            have h1 : 2 ^ (k - 2) ≤ 2 ^ e0 := Nat.pow_le_pow_right (by omega) he0_big
            have h2 : H = 2 * 2 ^ (k - 2) := by
              rw [hH_def, show k - 1 = (k - 2) + 1 by omega, pow_succ']
            have h3 : 2 ^ (k - 2) * m1 ≤ 2 ^ (k - 2) * 6 := by
              calc 2 ^ (k - 2) * m1 ≤ 2 ^ e0 * m1 := Nat.mul_le_mul_right _ h1
                _ ≤ 3 * H := hcase2_ub
                _ = 2 ^ (k - 2) * 6 := by rw [h2]; ring
            exact Nat.le_of_mul_le_mul_left h3 (by positivity)
          have hm1_15 : m1 = 1 ∨ m1 = 5 := by omega
          rcases hm1_15 with rfl | rfl
          · exfalso
            have he0_lt : e0 < k + 1 := by
              by_contra hge
              have : 2 ^ (k + 1) ≤ 2 ^ e0 := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have h2e0_le : 2 ^ e0 ≤ 2 * H := by
              have : e0 ≤ k := by omega
              calc 2 ^ e0 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this
                _ = 2 * H := h2H
            omega
          · have he0_eq : e0 = k - 2 := by
              by_contra hne
              have hge : k - 1 ≤ e0 := by omega
              have hHle : H ≤ 2 ^ e0 := by rw [hH_def]; exact Nat.pow_le_pow_right (by omega) hge
              have : 5 * H ≤ 5 * 2 ^ e0 := Nat.mul_le_mul_left 5 hHle
              omega
            have h10H : 2 ^ (e0 + 2) * 5 = 10 * H := by
              rw [he0_eq, show k - 2 + 2 = (k - 1) + 1 by omega, pow_succ', hH_def]; ring
            have h2e2_ltH : 2 ^ e2 < H := by
              rw [hH_def]
              exact Nat.pow_lt_pow_right (by omega) (by omega)
            omega
      let x : ℕ := (2 ^ e2 * m2 - 1) / 3
      have hx_eq : 3 * x + 1 = 2 ^ e2 * m2 := by omega
      have hx_lo : H ≤ x := by omega
      have hx_hi : x < 2 * H := by
        have h2e2_pos : 1 ≤ 2 ^ e2 := Nat.one_le_two_pow
        omega
      have hstep1 : accStep x = m2 := accStep_of_eq hm2_odd hx_eq
      have hstep2 : accStep m2 = m1 := accStep_of_eq hm1_odd hm2_eq
      refine ⟨[e2, e1], x, hx_lo, by rw [h2H]; exact hx_hi, ?_, Or.inr (by rw [hstep1, hstep2]), ?_⟩
      · simp only [List.foldl_cons, List.foldl_nil]
        rw [invStep_syrStep (by omega) hx_eq, invStep_syrStep (by omega) hm2_eq]
      · simp only [List.sum_cons, List.sum_nil, add_zero]
        rw [pow_add, mul_assoc]
        have h1 : 2 ^ e2 * (2 ^ e1 * m1) = 2 ^ e2 * (3 * m2 + 1) := by rw [hm2_eq]
        have h2 : 2 ^ e2 * (3 * m2 + 1) ≤ 4 * (2 ^ e2 * m2) := by
          calc 2 ^ e2 * (3 * m2 + 1) ≤ 2 ^ e2 * (4 * m2) := Nat.mul_le_mul_left _ (by omega)
            _ = 4 * (2 ^ e2 * m2) := by ring
        have h3 : 4 * (2 ^ e2 * m2) = 4 * (3 * x + 1) := by rw [hx_eq]
        omega

lemma fiber_card_bound {S : Finset ℕ} {j W y : ℕ}
    {e_of : ℕ → ℕ}
    (hS : ∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧ 3 * m + 1 = 2 ^ (e_of m) * y)
    (hW : W ≤ j) :
    S.card ≤ W + 1 := by
  classical
  by_cases hne : S.Nonempty
  · have hpos_y : 0 < y := by
      obtain ⟨m0, hm0⟩ := hne
      have := (hS m0 hm0).2.2
      by_contra hy0
      have hy : y = 0 := by omega
      rw [hy, mul_zero] at this
      omega
    have himg : (S.image e_of).Nonempty := hne.image e_of
    let e_min : ℕ := (S.image e_of).min' himg
    have he_min_mem : e_min ∈ S.image e_of := Finset.min'_mem _ himg
    obtain ⟨m_min, hm_min_S, hm_min_eq⟩ := Finset.mem_image.mp he_min_mem
    have hmap : ∀ m ∈ S, e_of m - e_min ∈ Finset.range (W + 1) := by
      intro m hm
      rw [Finset.mem_range]
      have hge : e_min ≤ e_of m := Finset.min'_le _ _ (Finset.mem_image_of_mem e_of hm)
      have hm_spec := hS m hm
      have hmin_spec := hS m_min hm_min_S
      have hpow_lt : 2 ^ (e_of m - e_min) < 2 ^ (W + 1) := by
        have hmul : 2 ^ (e_of m - e_min) * (3 * m_min + 1) = 3 * m + 1 := by
          rw [hmin_spec.2.2, hm_min_eq, hm_spec.2.2, ← mul_assoc, ← pow_add,
              Nat.sub_add_cancel hge]
        have h1 : 3 * 2 ^ (j - W) < 3 * m_min + 1 := by omega
        have h2 : 3 * m + 1 ≤ 3 * 2 ^ j := by omega
        have h3 : 2 ^ j = 2 ^ W * 2 ^ (j - W) := by
          rw [← pow_add, Nat.add_sub_of_le hW]
        have h4 : 2 ^ (e_of m - e_min) * (3 * 2 ^ (j - W)) < 3 * 2 ^ j := by
          calc 2 ^ (e_of m - e_min) * (3 * 2 ^ (j - W))
              < 2 ^ (e_of m - e_min) * (3 * m_min + 1) :=
                Nat.mul_lt_mul_of_pos_left h1 (by positivity)
            _ = 3 * m + 1 := hmul
            _ ≤ 3 * 2 ^ j := h2
        rw [h3] at h4
        have h5 : 2 ^ (e_of m - e_min) < 2 ^ W := by nlinarith [Nat.one_le_two_pow (n := j - W)]
        have h6 : 2 ^ W < 2 ^ (W + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hlt : e_of m - e_min < W + 1 := by
        by_contra hge'
        have : 2 ^ (W + 1) ≤ 2 ^ (e_of m - e_min) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact hlt
    have hinj : Set.InjOn (fun m => e_of m - e_min) (S : Set ℕ) := by
      intro a ha b hb hab
      have hga : e_min ≤ e_of a := Finset.min'_le _ _ (Finset.mem_image_of_mem e_of ha)
      have hgb : e_min ≤ e_of b := Finset.min'_le _ _ (Finset.mem_image_of_mem e_of hb)
      dsimp only at hab
      have heeq : e_of a = e_of b := by omega
      have hae := (hS a ha).2.2
      have hbe := (hS b hb).2.2
      rw [heeq] at hae
      omega
    have hcard := Finset.card_le_card_of_injOn (fun m => e_of m - e_min) hmap hinj
    simpa [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1.H1 := by
  classical
  intro b M W c k1 w0 hb5 hMpos hModd hW hc hk1 hw0 hwin
  have hb_odd : b % 2 = 1 := by omega
  refine ⟨2 * (W + 1) * 2 ^ (16 + W) * 2 ^ w0.sum * c, max (k1 + 12) (W + 13 + b),
    by positivity, by omega, fun k hk => ?_⟩
  have hk_ge12 : 12 ≤ k := by omega
  set j : ℕ := k - 12 with hj_def
  have hj_ge : k1 ≤ j := by omega
  have hW_le_j : W ≤ j := le_trans hk1 hj_ge
  obtain ⟨S, w, hSw, hSmass⟩ := hwin j hj_ge
  -- For every m ∈ S, wb m = w m ++ w0 is nonempty and reaches b.
  have hwb_spec : ∀ m ∈ S,
      ∃ (e : ℕ) (rest : List ℕ),
        w m ++ w0 = e :: rest ∧
        m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1) ∧
        rest.foldl syrStep ((3 * m + 1) / 2 ^ e, true) = (b, true) := by
    intro m hm
    obtain ⟨hmge, hmlt, hfoldM⟩ := hSw m hm
    have hfoldb : (w m ++ w0).foldl syrStep (m, true) = (b, true) :=
      syrStep_foldl_append hfoldM hw0
    cases hwb : w m ++ w0 with
    | nil =>
      rw [hwb] at hfoldb
      simp only [List.foldl_nil, Prod.mk.injEq, and_true] at hfoldb
      have hgtb : b < 2 ^ (j - W) := by
        have h1 : b < j - W := by omega
        exact lt_trans h1 Nat.lt_two_pow_self
      omega
    | cons e rest =>
      rw [hwb] at hfoldb
      obtain ⟨hmodd, he1, hdvd, hrest⟩ := syrStep_foldl_cons_spec hfoldb
      exact ⟨e, rest, rfl, hmodd, he1, hdvd, hrest⟩
  -- For every m ∈ S, construct its shell ancestor x(m) ∈ [2^(k-1), 2^k) and full path u(m) ++ rest(m).
  have hanc : ∀ m ∈ S,
      ∃ (x : ℕ) (u rest : List ℕ) (e : ℕ),
        w m ++ w0 = e :: rest ∧
        2 ^ (k - 1) ≤ x ∧ x < 2 ^ k ∧
        (u ++ rest).foldl syrStep (x, true) = (b, true) ∧
        (3 * m + 1 = 2 ^ e * ((3 * m + 1) / 2 ^ e)) ∧
        ((3 * m + 1) / 2 ^ e = accStep x ∨ (3 * m + 1) / 2 ^ e = accStep (accStep x)) ∧
        wordWeight (w m) * wordWeight w0 ≤ (2 ^ (16 + W) : ℚ) * wordWeight (u ++ rest) := by
    intro m hm
    obtain ⟨hmge, hmlt, _⟩ := hSw m hm
    obtain ⟨e, rest, hwb_eq, _, he1, hdvd, hrest⟩ := hwb_spec m hm
    set m1 : ℕ := (3 * m + 1) / 2 ^ e with hm1_def
    have hm1_eq : 3 * m + 1 = 2 ^ e * m1 := (Nat.mul_div_cancel' hdvd).symm
    have hm1_odd : m1 % 2 = 1 := syrStep_foldl_odd_start rest hb_odd hrest
    have hm1_pos : 1 ≤ m1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hm1_odd; norm_num at hm1_odd)
    have hm1_nd3 : m1 % 3 ≠ 0 := by
      intro h3
      have h3' : 3 ∣ 2 ^ e * m1 := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
      omega
    have hm1_small : 1024 * m1 ≤ 2 ^ (k - 1) := by
      have h2e : 2 ≤ 2 ^ e := by grind
      have hm1_lt : m1 < 2 ^ (k - 11) := by
        have h1 : 2 * m1 ≤ 3 * m + 1 := by nlinarith
        have h2 : 2 ^ (k - 11) = 2 * 2 ^ j := by
          rw [hj_def, show k - 11 = (k - 12) + 1 by omega, pow_succ']
        omega
      have hmul : 1024 * 2 ^ (k - 11) = 2 ^ (k - 1) := by
        rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add, show 10 + (k - 11) = k - 1 by omega]
      omega
    obtain ⟨u, x, hx_lo, hx_hi, hu_fold, hu_acc, hu_wt⟩ :=
      exists_shell_ancestor hk_ge12 hm1_pos hm1_odd hm1_nd3 hm1_small
    refine ⟨x, u, rest, e, hwb_eq, hx_lo, hx_hi, syrStep_foldl_append hu_fold hrest,
      hm1_eq, hu_acc, ?_⟩
    -- Weight bound: ω(w m) * ω(w0) = ω(e :: rest) ≤ 2^(16 + W) * ω(u ++ rest)
    have hwb_wt : wordWeight (w m) * wordWeight w0 = wordWeight (e :: rest) := by
      rw [← wordWeight_append, hwb_eq]
    rw [hwb_wt, wordWeight_append]
    have hcons : wordWeight (e :: rest) = ((3 : ℚ) / (2 ^ e : ℚ)) * wordWeight rest := by grind [wordWeight, List.length_cons, List.sum_cons, pow_succ, pow_add, Nat.cast_mul, Nat.cast_pow]
    rw [hcons]
    have hrest_nn : 0 ≤ wordWeight rest := wordWeight_nonneg rest
    have hfactor : (3 : ℚ) / (2 ^ e : ℚ) ≤ (2 ^ (16 + W) : ℚ) * wordWeight u := by
      unfold wordWeight
      have h3u : (3 : ℚ) ≤ ((3 ^ u.length : ℕ) : ℚ) := by
        have hulen : 1 ≤ u.length := by grind
        have : 3 ≤ 3 ^ u.length := by grind
        exact_mod_cast this
      have hnat_ineq : 2 ^ u.sum ≤ 2 ^ (16 + W) * 2 ^ e := by
        have h1 : 2 ^ u.sum * m1 ≤ 16 * 2 ^ k := by omega
        have h2 : 2 ^ (k - 12 - W) ≤ m := by omega
        have h3 : 2 ^ (k - 12 - W) * 2 ^ (16 + W) = 16 * 2 ^ k := by
          rw [← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
          grind
        have h4 : 2 ^ u.sum * (2 ^ e * m1) = 2 ^ e * (2 ^ u.sum * m1) := by ring
        have h5 : 2 ^ u.sum * (3 * m + 1) ≤ 2 ^ e * (16 * 2 ^ k) := by
          rw [hm1_eq, h4]; exact Nat.mul_le_mul_left _ h1
        have h6 : 2 ^ u.sum * 2 ^ (k - 12 - W) ≤ 2 ^ u.sum * (3 * m + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h7 : 2 ^ u.sum * 2 ^ (k - 12 - W) ≤ (2 ^ (16 + W) * 2 ^ e) * 2 ^ (k - 12 - W) := by
          calc 2 ^ u.sum * 2 ^ (k - 12 - W) ≤ 2 ^ e * (16 * 2 ^ k) := le_trans h6 h5
            _ = 2 ^ e * (2 ^ (k - 12 - W) * 2 ^ (16 + W)) := by rw [h3]
            _ = (2 ^ (16 + W) * 2 ^ e) * 2 ^ (k - 12 - W) := by ring
        exact Nat.le_of_mul_le_mul_right h7 (by positivity)
      have hq_ineq : ((2 ^ u.sum : ℕ) : ℚ) ≤ (2 ^ (16 + W) : ℚ) * (2 ^ e : ℚ) := by
        exact_mod_cast hnat_ineq
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 ^ e : ℚ))]
      have hmul : (3 : ℚ) * ((2 ^ u.sum : ℕ) : ℚ) ≤
          ((3 ^ u.length : ℕ) : ℚ) * ((2 ^ (16 + W) : ℚ) * (2 ^ e : ℚ)) :=
        mul_le_mul h3u hq_ineq (by positivity) (by positivity)
      have hden_u : (0 : ℚ) < ((2 ^ u.sum : ℕ) : ℚ) := by positivity
      calc (3 : ℚ) ≤ ((3 ^ u.length : ℕ) : ℚ) * ((2 ^ (16 + W) : ℚ) * (2 ^ e : ℚ)) /
            ((2 ^ u.sum : ℕ) : ℚ) := (le_div_iff₀ hden_u).mpr hmul
        _ = (2 ^ (16 + W) : ℚ) * (((3 ^ u.length : ℕ) : ℚ) / ((2 ^ u.sum : ℕ) : ℚ)) *
            (2 ^ e : ℚ) := by ring
    calc ((3 : ℚ) / (2 ^ e : ℚ)) * wordWeight rest
        ≤ ((2 ^ (16 + W) : ℚ) * wordWeight u) * wordWeight rest :=
          mul_le_mul_of_nonneg_right hfactor hrest_nn
      _ = (2 ^ (16 + W) : ℚ) * (wordWeight u * wordWeight rest) := by ring
  -- Extract choice functions on S
  let x_of : ℕ → ℕ := fun m => if hm : m ∈ S then (hanc m hm).choose else 0
  let path_of : ℕ → List ℕ := fun m =>
    if hm : m ∈ S then (hanc m hm).choose_spec.choose ++ (hanc m hm).choose_spec.choose_spec.choose
    else []
  let e_of : ℕ → ℕ := fun m =>
    if hm : m ∈ S then (hanc m hm).choose_spec.choose_spec.choose_spec.choose else 0
  have hx_spec : ∀ m ∈ S,
      2 ^ (k - 1) ≤ x_of m ∧ x_of m < 2 ^ k ∧
      (path_of m).foldl syrStep (x_of m, true) = (b, true) ∧
      3 * m + 1 = 2 ^ (e_of m) * ((3 * m + 1) / 2 ^ (e_of m)) ∧
      ((3 * m + 1) / 2 ^ (e_of m) = accStep (x_of m) ∨
        (3 * m + 1) / 2 ^ (e_of m) = accStep (accStep (x_of m))) ∧
      wordWeight (w m) * wordWeight w0 ≤ (2 ^ (16 + W) : ℚ) * wordWeight (path_of m) := by
    intro m hm
    have hs := (hanc m hm).choose_spec.choose_spec.choose_spec.choose_spec
    simp only [x_of, path_of, e_of, dif_pos hm]
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  -- Build S' = S.image x_of and pick max-weight preimage per fiber
  let S' : Finset ℕ := S.image x_of
  have hfib_ne : ∀ x ∈ S', (S.filter (fun m => x_of m = x)).Nonempty := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  have hfib_max : ∀ x ∈ S', ∃ m0 ∈ S.filter (fun m => x_of m = x),
      ∀ m ∈ S.filter (fun m => x_of m = x), wordWeight (path_of m) ≤ wordWeight (path_of m0) := by
    intro x hx
    exact Finset.exists_max_image (S.filter (fun m => x_of m = x))
      (fun m => wordWeight (path_of m)) (hfib_ne x hx)
  let rep : ℕ → ℕ := fun x => if hx : x ∈ S' then (hfib_max x hx).choose else 0
  let w' : ℕ → List ℕ := fun x => path_of (rep x)
  have hrep_spec : ∀ x ∈ S',
      rep x ∈ S ∧ x_of (rep x) = x ∧
      ∀ m ∈ S.filter (fun m => x_of m = x), wordWeight (path_of m) ≤ wordWeight (w' x) := by
    intro x hx
    have hmem : rep x ∈ S.filter (fun m => x_of m = x) := by
      simp only [rep, dif_pos hx]
      exact (hfib_max x hx).choose_spec.1
    have hmax : ∀ m ∈ S.filter (fun m => x_of m = x),
        wordWeight (path_of m) ≤ wordWeight (w' x) := by
      simp only [w', rep, dif_pos hx]
      exact (hfib_max x hx).choose_spec.2
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hmem
    exact ⟨h1, h2, hmax⟩
  -- Bound each fiber cardinality by 2 * (W + 1)
  have hfib_card : ∀ x ∈ S', (S.filter (fun m => x_of m = x)).card ≤ 2 * (W + 1) := by
    intro x _
    let F1 := (S.filter (fun m => x_of m = x)).filter (fun m => (3 * m + 1) / 2 ^ (e_of m) = accStep x)
    let F2 := (S.filter (fun m => x_of m = x)).filter (fun m => (3 * m + 1) / 2 ^ (e_of m) = accStep (accStep x))
    have hsub : S.filter (fun m => x_of m = x) ⊆ F1 ∪ F2 := by
      intro m hm
      obtain ⟨hmS, hmx⟩ := Finset.mem_filter.mp hm
      have hacc := (hx_spec m hmS).2.2.2.2.1
      rw [hmx] at hacc
      rcases hacc with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h2⟩)
    have hc1 : F1.card ≤ W + 1 := by
      refine fiber_card_bound (j := j) (W := W) (y := accStep x) (e_of := e_of) ?_ hW_le_j
      intro m hm
      obtain ⟨hmF, hmy⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmS, _⟩ := Finset.mem_filter.mp hmF
      refine ⟨(hSw m hmS).1, (hSw m hmS).2.1, ?_⟩
      rw [← hmy]
      exact (hx_spec m hmS).2.2.2.1
    have hc2 : F2.card ≤ W + 1 := by
      refine fiber_card_bound (j := j) (W := W) (y := accStep (accStep x)) (e_of := e_of) ?_ hW_le_j
      intro m hm
      obtain ⟨hmF, hmy⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmS, _⟩ := Finset.mem_filter.mp hmF
      refine ⟨(hSw m hmS).1, (hSw m hmS).2.1, ?_⟩
      rw [← hmy]
      exact (hx_spec m hmS).2.2.2.1
    calc (S.filter (fun m => x_of m = x)).card
        ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
      _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
      _ ≤ 2 * (W + 1) := by omega
  -- Assemble S' and w'
  refine ⟨S', w', ?_, ?_⟩
  · intro x hx
    obtain ⟨hrepS, hrepx, _⟩ := hrep_spec x hx
    have hs := hx_spec (rep x) hrepS
    rw [hrepx] at hs
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · -- Compare total weights
    have hsum1 : ∑ m ∈ S, wordWeight (w m) * wordWeight w0 ≤
        (2 ^ (16 + W) : ℚ) * ∑ m ∈ S, wordWeight (path_of m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m hm => (hx_spec m hm).2.2.2.2.2
    have hsum2 : ∑ m ∈ S, wordWeight (path_of m) ≤
        ((2 * (W + 1) : ℕ) : ℚ) * ∑ x ∈ S', wordWeight (w' x) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := x_of) (t := S')
            (fun m hm => Finset.mem_image_of_mem x_of hm), Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨_, _, hmax⟩ := hrep_spec x hx
      calc ∑ m ∈ S.filter (fun m => x_of m = x), wordWeight (path_of m)
          ≤ ∑ _m ∈ S.filter (fun m => x_of m = x), wordWeight (w' x) :=
            Finset.sum_le_sum hmax
        _ = ((S.filter (fun m => x_of m = x)).card : ℚ) * wordWeight (w' x) := by simp
        _ ≤ ((2 * (W + 1) : ℕ) : ℚ) * wordWeight (w' x) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card x hx) (wordWeight_nonneg _)
    have hw0_lb : (1 : ℚ) / ((2 ^ w0.sum : ℕ) : ℚ) ≤ wordWeight w0 := by
      unfold wordWeight
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (1 : ℕ) ≤ 3 ^ w0.length := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    have hS_nn : 0 ≤ ∑ m ∈ S, wordWeight (w m) :=
      Finset.sum_nonneg fun m _ => wordWeight_nonneg _
    have hchain : (1 : ℚ) / ((2 ^ w0.sum : ℕ) : ℚ) * (∑ m ∈ S, wordWeight (w m)) ≤
        (2 ^ (16 + W) : ℚ) * ((2 * (W + 1) : ℕ) : ℚ) * ∑ x ∈ S', wordWeight (w' x) := by
      calc (1 : ℚ) / ((2 ^ w0.sum : ℕ) : ℚ) * (∑ m ∈ S, wordWeight (w m))
          ≤ wordWeight w0 * (∑ m ∈ S, wordWeight (w m)) :=
            mul_le_mul_of_nonneg_right hw0_lb hS_nn
        _ = ∑ m ∈ S, wordWeight (w m) * wordWeight w0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
        _ ≤ (2 ^ (16 + W) : ℚ) * ∑ m ∈ S, wordWeight (path_of m) := hsum1
        _ ≤ (2 ^ (16 + W) : ℚ) * (((2 * (W + 1) : ℕ) : ℚ) * ∑ x ∈ S', wordWeight (w' x)) :=
            mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = (2 ^ (16 + W) : ℚ) * ((2 * (W + 1) : ℕ) : ℚ) * ∑ x ∈ S', wordWeight (w' x) := by ring
    have hmul_c : (1 : ℚ) ≤ ((2 ^ w0.sum : ℕ) : ℚ) * (c : ℚ) *
        ((2 ^ (16 + W) : ℚ) * ((2 * (W + 1) : ℕ) : ℚ) * ∑ x ∈ S', wordWeight (w' x)) := by
      have h1 : (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, wordWeight (w m) := hSmass
      have h2 : (c : ℚ) * ∑ m ∈ S, wordWeight (w m) =
          ((2 ^ w0.sum : ℕ) : ℚ) * (c : ℚ) *
            ((1 : ℚ) / ((2 ^ w0.sum : ℕ) : ℚ) * ∑ m ∈ S, wordWeight (w m)) := by
        field_simp
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hchain (by positivity))
    have hcast : ((2 * (W + 1) * 2 ^ (16 + W) * 2 ^ w0.sum * c : ℕ) : ℚ) *
        ∑ x ∈ S', wordWeight (w' x) =
        ((2 ^ w0.sum : ℕ) : ℚ) * (c : ℚ) *
          ((2 ^ (16 + W) : ℚ) * ((2 * (W + 1) : ℕ) : ℚ) * ∑ x ∈ S', wordWeight (w' x)) := by
      push_cast; ring
    rw [← hcast] at hmul_c
    exact hmul_c
