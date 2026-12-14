import OMAStatements.S_mo_38971

namespace OMA.R_mo_38971_R1

/-- One terminal unit class at some fixed decimal precision suffices. -/
def H1 : Prop := ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 1 < b → Nat.ModEq (10 ^ d) b 1 →
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, k ≤ C * (Nat.digits 10 (b ^ k)).sum

/-- The two nontrivial idempotent classes, at any fixed positive precision. -/
def H2 : Prop := ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 1 < b →
  ((2 ^ d ∣ b ∧ Nat.ModEq (5 ^ d) b 1) ∨ (5 ^ d ∣ b ∧ Nat.ModEq (2 ^ d) b 1)) →
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, k ≤ C * (Nat.digits 10 (b ^ k)).sum

lemma digit_step (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases h : n = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide) h, List.sum_cons]

lemma digit_succ (n : ℕ) : (Nat.digits 10 (n + 1)).sum ≤ (Nat.digits 10 n).sum + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      decide
    have h := ih (n / 10) (Nat.div_lt_self (by omega) (by decide))
    rw [digit_step (n + 1), digit_step n]
    by_cases carry : n % 10 = 9
    · rw [show (n + 1) % 10 = 0 by omega, show (n + 1) / 10 = n / 10 + 1 by omega]
      omega
    · rw [show (n + 1) % 10 = n % 10 + 1 by omega, show (n + 1) / 10 = n / 10 by omega]
      omega

lemma digit_add_le (n r : ℕ) : (Nat.digits 10 (n + r)).sum ≤ (Nat.digits 10 n).sum + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := digit_succ (n + r)
    rw [← Nat.add_assoc n r 1]
    omega

lemma digit_mul_le (c n : ℕ) : (Nat.digits 10 (c * n)).sum ≤ c * (Nat.digits 10 n).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · simp [zero]
    have smaller := ih (n / 10) (Nat.div_lt_self (by omega) (by decide))
    have e : c * n = 10 * (c * (n / 10)) + c * (n % 10) := by
      nth_rw 1 [← Nat.mod_add_div n 10]
      ring
    rw [e, digit_step n, Nat.mul_add]
    apply (digit_add_le _ _).trans
    rw [digit_step (10 * (c * (n / 10)))]
    simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 10), zero_add]
    omega

/-- The exponent may be rounded up to the next multiple of t at bounded cost. -/
lemma transfer {a t C : ℕ} (ha : 0 < a) (ht : 0 < t) (hC : 0 < C)
    (bound : ∀ m : ℕ, m ≤ C * (Nat.digits 10 ((a ^ t) ^ m)).sum) :
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, k ≤ D * (Nat.digits 10 (a ^ k)).sum := by
  refine ⟨t * C * a ^ t, by positivity, ?_⟩
  intro k
  let j := t - k % t
  have rem := Nat.mod_lt k ht
  have decomp := Nat.mod_add_div k t
  have exp : t * (k / t + 1) = j + k := by dsimp [j]; rw [Nat.mul_add, Nat.mul_one]; omega
  have h := bound (k / t + 1)
  rw [← pow_mul, exp, pow_add] at h
  have factor : a ^ j ≤ a ^ t := Nat.pow_le_pow_right ha (Nat.sub_le ..)
  calc
    k ≤ t * (k / t + 1) := by omega
    _ ≤ t * (C * (Nat.digits 10 (a ^ j * a ^ k)).sum) := Nat.mul_le_mul_left _ h
    _ ≤ t * (C * ((a ^ t) * (Nat.digits 10 (a ^ k)).sum)) := by
      gcongr
      exact (digit_mul_le _ _).trans (Nat.mul_le_mul_right _ factor)
    _ = _ := by ring

lemma mixed_power {u p q d : ℕ} (hp : p ∣ u) (hq : u.Coprime q) (pos : 0 < q) :
    ∃ e : ℕ, 0 < e ∧ p ^ d ∣ u ^ e ∧ Nat.ModEq (q ^ d) (u ^ e) 1 := by
  let f := (q ^ d).totient
  have hf : 0 < f := Nat.totient_pos.mpr (pow_pos pos d)
  refine ⟨f * (d + 1), by positivity, ?_, ?_⟩
  · have le : d ≤ f * (d + 1) := by nlinarith
    exact (pow_dvd_pow_of_dvd hp d).trans (pow_dvd_pow u le)
  · have h := Nat.ModEq.pow_totient (hq.pow_right d)
    simpa [pow_mul, f] using h.pow (d + 1)

lemma stripped_bound {u : ℕ} (hu : 1 < u) (strip : ¬10 ∣ u) (h1 : H1) (h2 : H2) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, k ≤ C * (Nat.digits 10 (u ^ k)).sum := by
  obtain ⟨d, hd, unit⟩ := h1
  obtain ⟨t, ht, mixed⟩ := h2
  have finish (e : ℕ) (he : 0 < e)
      (h : ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, k ≤ C * (Nat.digits 10 ((u ^ e) ^ k)).sum) :
      ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, k ≤ C * (Nat.digits 10 (u ^ k)).sum := by
    obtain ⟨C, hC, bound⟩ := h
    exact transfer (by omega : 0 < u) he hC bound
  by_cases two : 2 ∣ u
  · have five : ¬5 ∣ u := by
      intro h
      exact strip ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd two h)
    obtain ⟨e, he, he2, he5⟩ := mixed_power (d := t) two ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr five).symm (by decide)
    exact finish e he (mixed _ (one_lt_pow' hu he.ne') (Or.inl ⟨he2, he5⟩))
  by_cases five : 5 ∣ u
  · obtain ⟨e, he, he5, he2⟩ := mixed_power (d := t) five (Nat.prime_two.coprime_iff_not_dvd.mpr two).symm (by decide)
    exact finish e he (mixed _ (one_lt_pow' hu he.ne') (Or.inr ⟨he5, he2⟩))
  have cp : u.Coprime 10 := ((Nat.prime_two.coprime_iff_not_dvd.mpr two).symm).mul_right
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr five).symm
  let e := (10 ^ d).totient
  have he : 0 < e := Nat.totient_pos.mpr (by positivity)
  exact finish e he (unit _ (one_lt_pow' hu he.ne') (Nat.ModEq.pow_totient (cp.pow_right d)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_38971.main := by
  intro h1 h2 a ha notPow
  obtain ⟨v, u, strip, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 10 (by decide)
  have pos : 0 < u := by by_contra! h; simp [show u = 0 by omega] at eq; omega
  have gt : 1 < u := by
    by_contra! h
    exact notPow v (by simpa [show u = 1 by omega] using eq)
  obtain ⟨C, hC, bound⟩ := stripped_bound gt strip h1 h2
  refine ⟨C, 0, hC, ?_⟩
  intro s _ k low
  rw [eq, mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (pow_pos pos k)] at low
  simp only [List.sum_append, List.sum_replicate, nsmul_zero, zero_add] at low
  exact (bound k).trans (Nat.mul_le_mul_left C low)

end OMA.R_mo_38971_R1
