import OMAStatements.S_oeis_a369871

namespace OMA_A369871_Proof

open OMA.S_oeis_a369871

/-- If `k * A + t^2 = s^2` with `s, t` coprime, then `A` is coprime to both `s` and `t`. -/
lemma cb {s t k A : ℕ} (c : Nat.Coprime s t) (a : k * A + t ^ 2 = s ^ 2) :
    Nat.Coprime s A ∧ Nat.Coprime t A := by
  refine ⟨Nat.coprime_of_dvd fun l h d e => ?_, Nat.coprime_of_dvd fun l h d e => ?_⟩
  · have b : l ∣ t ^ 2 := by
      rw [show t ^ 2 = s ^ 2 - k * A by omega]
      exact Nat.dvd_sub (dvd_pow d two_ne_zero) (dvd_mul_of_dvd_right e k)
    have g := Nat.dvd_gcd d (h.dvd_of_dvd_pow b)
    rw [c] at g
    exact h.one_lt.ne' (Nat.dvd_one.1 g)
  · have b : l ∣ s ^ 2 := by
      rw [← a]
      exact dvd_add (dvd_mul_of_dvd_right e k) (dvd_pow d two_ne_zero)
    have g := Nat.dvd_gcd (h.dvd_of_dvd_pow b) d
    rw [c] at g
    exact h.one_lt.ne' (Nat.dvd_one.1 g)

/-- Euclid's formula, odd short leg `s t`. -/
lemma o (s t A B : ℕ) (c : Nat.Coprime s t) (i : 0 < t) (j : 3 * t ≤ s)
    (a : 2 * A + t ^ 2 = s ^ 2) (b : 2 * B = s ^ 2 + t ^ 2) : IsPPT (s * t) A B := by
  have d : B = A + t ^ 2 := by omega
  refine ⟨Nat.mul_pos (by omega) i, by nlinarith, ?_, ?_⟩
  · rw [d, mul_pow, ← a]; ring
  · obtain ⟨g, e⟩ := cb c a
    exact g.mul_left e

/-- Euclid's formula, even short leg `2 s t`. -/
lemma e (s t D : ℕ) (c : Nat.Coprime s t) (a : (s + t) % 2 = 1) (i : 0 < t)
    (j : 3 * t ≤ s) (d : D + t ^ 2 = s ^ 2) : IsPPT (2 * s * t) D (D + 2 * t ^ 2) := by
  have h : 0 < s := by omega
  refine ⟨by positivity, by nlinarith, ?_, ?_⟩
  · rw [show (2 * s * t) ^ 2 = 4 * t ^ 2 * s ^ 2 by ring, ← d]; ring
  · have q : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := fun x => by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
    have f : ¬ 2 ∣ D := by
      intro h
      have g := q s
      have k := q t
      omega
    obtain ⟨g, k⟩ := cb (k := 1) c (show 1 * D + t ^ 2 = s ^ 2 by omega)
    exact ((Nat.prime_two.coprime_iff_not_dvd.2 f).mul_left g).mul_left k

lemma u (s t : ℕ) (a : s % 2 = 1) (b : t % 2 = 1) (h : t ≤ s) :
    2 * ((s ^ 2 - t ^ 2) / 2) + t ^ 2 = s ^ 2 ∧ 2 * ((s ^ 2 + t ^ 2) / 2) = s ^ 2 + t ^ 2 := by
  have c : s ^ 2 % 2 = 1 ∧ t ^ 2 % 2 = 1 := by simp [Nat.pow_mod, a, b]
  have d := Nat.pow_le_pow_left h 2
  omega

/-- For an odd prime `p`, there are arbitrarily large `m` with two triangles and `minFac m = p`. -/
lemma w (p : ℕ) (h : p.Prime) (b : p ≠ 2) (N : ℕ) :
    ∃ m, N < m ∧ MultiShortLeg m ∧ Nat.minFac m = p := by
  have d : 3 ≤ p := by have := h.two_le; omega
  obtain ⟨q, s, i⟩ := Nat.exists_infinite_primes (p + N + 1)
  obtain ⟨r, t, j⟩ := Nat.exists_infinite_primes (q + 1)
  have k := (h.eq_two_or_odd).resolve_left b
  have l := (i.eq_two_or_odd).resolve_left (by omega)
  have m := (j.eq_two_or_odd).resolve_left (by omega)
  have e := (Nat.coprime_primes h i).2 (by omega)
  have f := (Nat.coprime_primes h j).2 (by omega)
  have g := (Nat.le_mul_of_pos_right p i.pos).trans (Nat.le_mul_of_pos_right _ j.pos)
  refine ⟨p * q * r, ?_, ?_, ?_⟩
  · have a := (Nat.le_mul_of_pos_left q h.pos).trans (Nat.le_mul_of_pos_right _ j.pos)
    omega
  · have a : (p * q * r) % 2 = 1 := by rw [Nat.mul_mod, Nat.mul_mod p q, k, l, m]
    obtain ⟨c, n⟩ := u (p * q * r) 1 a (by norm_num) (by omega)
    have x := o (p * q * r) 1 _ _ (Nat.coprime_one_right _) one_pos (by omega) c n
    rw [mul_one] at x
    have z : (q * r) % 2 = 1 := by rw [Nat.mul_mod, l, m]
    have v : p ≤ q * r := by nlinarith
    obtain ⟨w, n⟩ := u (q * r) p z k v
    have y := o (q * r) p _ _ (e.mul_right f).symm h.pos (by nlinarith) w n
    rw [show q * r * p = p * q * r by ring] at y
    refine ⟨_, _, _, _, x, y, fun a => ?_⟩
    rw [a] at c
    have a : (q * r) ^ 2 * (p ^ 2 - 1) + 1 = p ^ 2 := by
      rw [show (p * q * r) ^ 2 = p ^ 2 * (q * r) ^ 2 by ring] at c
      have b : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ h.pos
      zify [b] at c w ⊢
      nlinarith
    nlinarith [Nat.one_le_pow 2 _ (Nat.mul_pos i.pos j.pos), show 9 ≤ p ^ 2 by nlinarith]
  · apply le_antisymm (Nat.minFac_le_of_dvd h.two_le (dvd_mul_of_dvd_left (dvd_mul_right p q) r))
    have c := Nat.minFac_prime (show p * q * r ≠ 1 by omega)
    rcases (c.dvd_mul).1 (Nat.minFac_dvd (p * q * r)) with a | a
    · rcases (c.dvd_mul).1 a with b | b
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq c h).1 b).symm
      · rw [(Nat.prime_dvd_prime_iff_eq c i).1 b]; omega
    · rw [(Nat.prime_dvd_prime_iff_eq c j).1 a]; omega

lemma v (N : ℕ) : ∃ m, N < m ∧ MultiShortLeg m ∧ Nat.minFac m = 2 := by
  obtain ⟨r, s, j⟩ := Nat.exists_infinite_primes (N + 5)
  refine ⟨12 * r, by omega, ?_, ?_⟩
  · have x := e (6 * r) 1 _ (Nat.coprime_one_right _) (by omega) one_pos (by omega)
      (Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 2))
    rw [show 2 * (6 * r) * 1 = 12 * r by ring] at x
    have c : Nat.Coprime (2 * r) 3 := Nat.Coprime.mul_left (by norm_num)
      ((Nat.coprime_primes j Nat.prime_three).2 (by omega))
    have y := e (2 * r) 3 _ c (by omega) (by norm_num) (by omega)
      (Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 2))
    rw [show 2 * (2 * r) * 3 = 12 * r by ring] at y
    refine ⟨_, _, _, _, x, y, fun a => ?_⟩
    rw [show (6 * r) ^ 2 = 36 * r ^ 2 by ring, show (2 * r) ^ 2 = 4 * r ^ 2 by ring] at a
    have b : 9 ≤ 4 * r ^ 2 := by nlinarith
    omega
  · rw [Nat.minFac_eq_two_iff]; exact ⟨6 * r, by ring⟩

end OMA_A369871_Proof

open OMA_A369871_Proof OMA.S_oeis_a369871 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369871.main := by
  classical
  intro p h
  have e : ∀ N, ∃ m, N < m ∧ MultiShortLeg m ∧ Nat.minFac m = p := by
    intro N
    by_cases a : p = 2
    · subst a; exact v N
    · exact w p h a N
  set T := {m : ℕ | MultiShortLeg m ∧ Nat.minFac m = p} with s
  have i : T.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, b⟩
    obtain ⟨m, c, d⟩ := e B
    have := b d
    omega
  have j : (fun m => Nat.count MultiShortLeg m + 1) '' T ⊆ {n : ℕ | 1 ≤ n ∧ a n = p} := by
    rintro _ ⟨m, ⟨c, b⟩, rfl⟩
    refine ⟨by simp only; omega, ?_⟩
    simp only [a, Nat.add_sub_cancel, Nat.nth_count c, b]
  refine Set.Infinite.mono j (Set.Infinite.image ?_ i)
  intro x hx y hy hxy
  exact Nat.count_injective hx.1 hy.1 (by simp only at hxy; omega)
