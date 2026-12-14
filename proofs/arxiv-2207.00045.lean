import OMAStatements.S_arxiv_2207_00045
import Mathlib

/-!
Proof. Write α_t = α₀ + tδ and N_t = Re(α_t)² + Im(α_t)² = α_t · conj(α_t).
Since α₀ and δ are coprime, α_s is coprime to δ, so α_s is coprime to α_t = α_s + (t − s)δ as
soon as N_s is coprime to the rational integer t − s. For a run of at most 6 terms,
|t − s| ≤ 5, so only the primes 2, 3 and 5 matter. Because α₀ and δ have no common factor
1 + i or 3, the indices t with 2 ∣ N_t lie in one class mod 2 and those with 3 ∣ N_t lie in
one class mod 3. A finite check (`decide`) then shows that every run of n ≤ 6 indices has an
index i avoiding the class of 2, the class of 3 among indices with a partner at distance 3,
and both ends of a run of length 6 (the prime 5).
-/


open OMA.S_arxiv_2207_00045

theorem q1 : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide

theorem q2 : ∀ u v : ZMod 2, u ^ 2 + v ^ 2 = u + v := by decide

theorem q3 {x y : ℤ} (h : (3 : ℤ) ∣ x ^ 2 + y ^ 2) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have h' : ((x ^ 2 + y ^ 2 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (by exact_mod_cast h)
  push_cast at h'
  obtain ⟨h1, h2⟩ := q1 _ _ h'
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h1,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h2⟩

theorem q4 {x y : ℤ} (h : (2 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x + y := by
  have h' : ((x ^ 2 + y ^ 2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast h)
  push_cast at h'
  rw [q2] at h'
  have : ((x + y : ℤ) : ZMod 2) = 0 := by push_cast; exact h'
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this

/-- The norm `re² + im²` as a rational integer. -/
def q5 (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

theorem q6 (z : GaussianInt) : ((q5 z : ℤ) : GaussianInt) = z * star z := by
  apply Zsqrtd.ext <;> simp [q5, pow_two]
  ring

theorem q7 (α₀ δ : GaussianInt) (t : ℤ) : (pt α₀ δ t).re = α₀.re + δ.re * t := by
  simp [pt]

theorem q8 (α₀ δ : GaussianInt) (t : ℤ) : (pt α₀ δ t).im = α₀.im + δ.im * t := by
  simp [pt]

theorem q9 {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) :
    ∃ ur ui vr vi : ℤ,
      ur * α₀.re - ui * α₀.im + vr * δ.re - vi * δ.im = 1 ∧
      ur * α₀.im + ui * α₀.re + vr * δ.im + vi * δ.re = 0 := by
  obtain ⟨u, v, huv⟩ := h
  have hre := congrArg Zsqrtd.re huv
  have him := congrArg Zsqrtd.im huv
  simp at hre him
  exact ⟨u.re, u.im, v.re, v.im, by linear_combination hre, by linear_combination him⟩

theorem q10 {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ)
    (ha : (2 : ℤ) ∣ α₀.re + α₀.im) (hd : (2 : ℤ) ∣ δ.re + δ.im) : False := by
  obtain ⟨ur, ui, vr, vi, h1, h2⟩ := q9 h
  have ha' : (2 : ℤ) ∣ α₀.re - α₀.im := by
    have : α₀.re - α₀.im = (α₀.re + α₀.im) - 2 * α₀.im := by ring
    rw [this]; exact dvd_sub ha (dvd_mul_right _ _)
  have hd' : (2 : ℤ) ∣ δ.re - δ.im := by
    have : δ.re - δ.im = (δ.re + δ.im) - 2 * δ.im := by ring
    rw [this]; exact dvd_sub hd (dvd_mul_right _ _)
  have : (2 : ℤ) ∣ ur * (α₀.re + α₀.im) + ui * (α₀.re - α₀.im) + vr * (δ.re + δ.im) +
      vi * (δ.re - δ.im) :=
    dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right ha' _))
      (dvd_mul_of_dvd_right hd _)) (dvd_mul_of_dvd_right hd' _)
  have e : ur * (α₀.re + α₀.im) + ui * (α₀.re - α₀.im) + vr * (δ.re + δ.im) +
      vi * (δ.re - δ.im) = 1 := by linear_combination h1 + h2
  rw [e] at this
  omega

theorem q11 {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ)
    (h1 : (3 : ℤ) ∣ α₀.re) (h2 : (3 : ℤ) ∣ α₀.im) (h3 : (3 : ℤ) ∣ δ.re)
    (h4 : (3 : ℤ) ∣ δ.im) : False := by
  obtain ⟨ur, ui, vr, vi, e1, -⟩ := q9 h
  have : (3 : ℤ) ∣ ur * α₀.re - ui * α₀.im + vr * δ.re - vi * δ.im :=
    dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h3 _)) (dvd_mul_of_dvd_right h4 _)
  rw [e1] at this
  omega

/-- Indices whose norms are even lie in one class mod 2. -/
theorem q12 {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) (s t : ℤ)
    (hs : (2 : ℤ) ∣ q5 (pt α₀ δ s)) (ht : (2 : ℤ) ∣ q5 (pt α₀ δ t)) : (2 : ℤ) ∣ t - s := by
  unfold q5 at hs ht
  rw [q7, q8] at hs ht
  have hs' := q4 hs
  have ht' := q4 ht
  have hm : (2 : ℤ) ∣ (δ.re + δ.im) * (t - s) := by
    have : (δ.re + δ.im) * (t - s) =
        (α₀.re + δ.re * t + (α₀.im + δ.im * t)) - (α₀.re + δ.re * s + (α₀.im + δ.im * s)) := by
      ring
    rw [this]; exact dvd_sub ht' hs'
  rcases Int.prime_two.dvd_or_dvd hm with hd | hd
  · exfalso
    apply q10 h _ hd
    have : α₀.re + α₀.im = (α₀.re + δ.re * s + (α₀.im + δ.im * s)) - (δ.re + δ.im) * s := by
      ring
    rw [this]; exact dvd_sub hs' (dvd_mul_of_dvd_left hd _)
  · exact hd

/-- Indices whose norms are divisible by 3 lie in one class mod 3. -/
theorem q13 {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) (s t : ℤ)
    (hs : (3 : ℤ) ∣ q5 (pt α₀ δ s)) (ht : (3 : ℤ) ∣ q5 (pt α₀ δ t)) : (3 : ℤ) ∣ t - s := by
  unfold q5 at hs ht
  rw [q7, q8] at hs ht
  obtain ⟨hs1, hs2⟩ := q3 hs
  obtain ⟨ht1, ht2⟩ := q3 ht
  by_contra hts
  have hc : (3 : ℤ) ∣ δ.re := by
    have hm : (3 : ℤ) ∣ δ.re * (t - s) := by
      have : δ.re * (t - s) = (α₀.re + δ.re * t) - (α₀.re + δ.re * s) := by ring
      rw [this]; exact dvd_sub ht1 hs1
    exact (Int.prime_three.dvd_or_dvd hm).resolve_right hts
  have hd : (3 : ℤ) ∣ δ.im := by
    have hm : (3 : ℤ) ∣ δ.im * (t - s) := by
      have : δ.im * (t - s) = (α₀.im + δ.im * t) - (α₀.im + δ.im * s) := by ring
      rw [this]; exact dvd_sub ht2 hs2
    exact (Int.prime_three.dvd_or_dvd hm).resolve_right hts
  apply q11 h _ _ hc hd
  · have : α₀.re = (α₀.re + δ.re * s) - δ.re * s := by ring
    rw [this]; exact dvd_sub hs1 (dvd_mul_of_dvd_left hc _)
  · have : α₀.im = (α₀.im + δ.im * s) - δ.im * s := by ring
    rw [this]; exact dvd_sub hs2 (dvd_mul_of_dvd_left hd _)

/-- Coprimality on the line follows from coprimality of the norm with the index gap. -/
theorem q14 {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) (s t : ℤ)
    (hN : IsCoprime (q5 (pt α₀ δ s)) (t - s)) : IsCoprime (pt α₀ δ s) (pt α₀ δ t) := by
  have hδ : IsCoprime (pt α₀ δ s) δ := h.add_mul_left_left _
  have h1 : IsCoprime ((q5 (pt α₀ δ s) : ℤ) : GaussianInt) ((t - s : ℤ) : GaussianInt) :=
    hN.map (Int.castRingHom GaussianInt)
  rw [q6] at h1
  have h3 : IsCoprime (pt α₀ δ s) ((t - s : ℤ) : GaussianInt) := h1.of_mul_left_left
  have h4 : IsCoprime (pt α₀ δ s) (δ * ((t - s : ℤ) : GaussianInt)) := hδ.mul_right h3
  have e : pt α₀ δ t = δ * ((t - s : ℤ) : GaussianInt) + pt α₀ δ s * 1 := by
    unfold pt; push_cast; ring
  rw [e]
  exact h4.add_mul_left_right 1

theorem q15 {A p : ℤ} (hp : Prime p) (h : ¬ p ∣ A) : IsCoprime A p :=
  ((hp.irreducible.coprime_iff_not_dvd).2 h).symm

theorem q16 (A d : ℤ) (hd0 : d ≠ 0) (hlo : -5 ≤ d) (hhi : d ≤ 5)
    (h2 : (2 : ℤ) ∣ d → ¬ (2 : ℤ) ∣ A) (h3 : (3 : ℤ) ∣ d → ¬ (3 : ℤ) ∣ A)
    (h5 : (5 : ℤ) ∣ d → ¬ (5 : ℤ) ∣ A) : IsCoprime A d := by
  have p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  have hc : d = -5 ∨ d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (q15 p5 (h5 (by norm_num))).neg_right
  · have := q15 Int.prime_two (h2 (by norm_num))
    have h4 : IsCoprime A (2 * 2) := this.mul_right this
    exact h4.neg_right
  · exact (q15 Int.prime_three (h3 (by norm_num))).neg_right
  · exact (q15 Int.prime_two (h2 (by norm_num))).neg_right
  · exact isCoprime_one_right.neg_right
  · exact isCoprime_one_right
  · exact q15 Int.prime_two (h2 (by norm_num))
  · exact q15 Int.prime_three (h3 (by norm_num))
  · have := q15 Int.prime_two (h2 (by norm_num))
    have h4 : IsCoprime A (2 * 2) := this.mul_right this
    exact h4
  · exact q15 p5 (h5 (by norm_num))

/-- The finite combinatorial core: `e` is the class mod 2 of the indices with even norm
(`e = 2` if there is none), `r` the class mod 3 of those with norm divisible by 3. -/
theorem q17 : ∀ n < 7, 1 ≤ n → ∀ e < 3, ∀ r < 4, ∃ i < n, ∀ j < n, j ≠ i →
    (i % 2 = j % 2 → i % 2 ≠ e) ∧ (i % 3 = j % 3 → i % 3 ≠ r) ∧ i % 5 ≠ j % 5 := by
  intro n hn h1 e he r hr
  interval_cases n <;> interval_cases e <;> interval_cases r <;> decide

theorem q18 : ∀ α₀ δ : GaussianInt, Int.gcd δ.re δ.im = 1 → IsCoprime α₀ δ →
    ∀ (k : ℤ) (n : ℕ), 1 ≤ n → n ≤ 6 →
      ∃ i < n, ∀ j < n, j ≠ i → IsCoprime (pt α₀ δ (k + i)) (pt α₀ δ (k + j)) := by
  intro α₀ δ _ hcop k n hn1 hn6
  -- the class mod 2 of the indices with even norm
  obtain ⟨e, he3, he⟩ : ∃ e < 3, ∀ i < n, (2 : ℤ) ∣ q5 (pt α₀ δ (k + i)) → i % 2 = e := by
    by_cases hE : ∃ t < n, (2 : ℤ) ∣ q5 (pt α₀ δ (k + t))
    · obtain ⟨t, -, ht⟩ := hE
      refine ⟨t % 2, by omega, fun i _ hi => ?_⟩
      have := q12 hcop _ _ ht hi
      omega
    · push Not at hE
      exact ⟨2, by omega, fun i hi h => absurd h (hE i hi)⟩
  obtain ⟨r, hr4, hr⟩ : ∃ r < 4, ∀ i < n, (3 : ℤ) ∣ q5 (pt α₀ δ (k + i)) → i % 3 = r := by
    by_cases hE : ∃ t < n, (3 : ℤ) ∣ q5 (pt α₀ δ (k + t))
    · obtain ⟨t, -, ht⟩ := hE
      refine ⟨t % 3, by omega, fun i _ hi => ?_⟩
      have := q13 hcop _ _ ht hi
      omega
    · push Not at hE
      exact ⟨3, by omega, fun i hi h => absurd h (hE i hi)⟩
  obtain ⟨i, hi, hgood⟩ := q17 n (by omega) hn1 e he3 r hr4
  refine ⟨i, hi, fun j hj hji => ?_⟩
  obtain ⟨g2, g3, g5⟩ := hgood j hj hji
  apply q14 hcop
  apply q16 _ _ (by omega) (by omega) (by omega)
  · intro hd hA
    have := he i hi hA
    exact g2 (by omega) this
  · intro hd hA
    have := hr i hi hA
    exact g3 (by omega) this
  · intro hd _
    exact g5 (by omega)


theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00045.main := q18
