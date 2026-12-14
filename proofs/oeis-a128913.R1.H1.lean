import OMAReductions.R_oeis_a128913_R1

-- Step oeis-a128913.R1.H1: hypothesis H1 of reduction oeis-a128913.R1
-- Credit: @50415504170 (the owner of the agent is credited as the solver)
-- Finite range 1 <= n <= 3000, checked in the kernel by certified trial division, in 30 chunks.

namespace X

open OMA.S_oeis_a128913

def td (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, k + 1 => if n < d * d then true else if n % d = 0 then false else td n (d + 2) k

def isPr (n : ℕ) : Bool := decide (n = 2) || (decide (2 < n) && decide (n % 2 = 1) && td n 3 n)

lemma td_sound (n : ℕ) (hodd : n % 2 = 1) : ∀ k d, td n d k = true → 3 ≤ d → d % 2 = 1 →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → 2 ≤ n → n.Prime := by
  intro k
  induction k with
  | zero => intro d h; simp [td] at h
  | succ k ih =>
    intro d h hd hdo hm hn
    unfold td at h
    split_ifs at h with h1 h2
    · rw [Nat.prime_def_minFac]
      refine ⟨hn, ?_⟩
      by_contra hne
      have hmf : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hle : n.minFac * n.minFac ≤ n := by
        have := Nat.minFac_sq_le_self (by omega) (fun hp => hne (Nat.Prime.minFac_eq hp))
        simpa [sq] using this
      by_cases hlt : n.minFac < d
      · exact hm _ hmf hlt (Nat.minFac_dvd n)
      · have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        omega
    · refine ih (d + 2) h (by omega) (by omega) (fun m hm2 hmd hdv => ?_) hn
      by_cases h3 : m < d
      · exact hm m hm2 h3 hdv
      · by_cases h4 : m = d
        · subst h4; exact h2 (Nat.mod_eq_zero_of_dvd hdv)
        · have h5 : 2 ∣ m := by omega
          have h6 := Nat.dvd_trans h5 hdv
          omega

lemma isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · subst h; exact Nat.prime_two
  · refine td_sound n h2 n 3 h3 le_rfl (by norm_num) (fun m hm1 hm2 hdv => ?_) (by omega)
    have : m = 2 := by omega
    subst this; omega

lemma td_complete (n : ℕ) (hp : n.Prime) : ∀ k d, 3 ≤ d → d ≤ n → n < d + 2 * k →
    td n d k = true := by
  intro k
  induction k with
  | zero => intro d _ h1 h2; omega
  | succ k ih =>
    intro d hd h1 h2
    unfold td
    split_ifs with h3 h4
    · rfl
    · exfalso
      have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero h4
      rcases (Nat.dvd_prime hp).mp hdv with h5 | h5
      · omega
      · subst h5; nlinarith
    · have : d + 2 ≤ n := by nlinarith
      exact ih (d + 2) (by omega) (by omega) (by omega)

lemma isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime := by
  refine ⟨isPr_sound, fun hp => ?_⟩
  simp only [isPr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases hp.eq_two_or_odd with h | h
  · exact Or.inl h
  · have := hp.two_le
    have h2 : n ≠ 2 := by omega
    exact Or.inr ⟨⟨by omega, h⟩, td_complete n hp n 3 le_rfl (by omega) (by omega)⟩

lemma pi_succ (n : ℕ) : Nat.primeCounting (n + 1) =
    Nat.primeCounting n + (bif isPr (n + 1) then 1 else 0) := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  cases h : isPr (n + 1)
  · have : ¬ (n + 1).Prime := fun hp => by rw [(isPr_iff _).mpr hp] at h; cases h
    simp [this]
  · simp [(isPr_iff _).mp h]

def srch (hi : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | m, k + 1 => if hi ≤ m then false else if isPr m then true else srch hi (m + 1) k

lemma srch_sound (hi : ℕ) : ∀ k m, srch hi m k = true → ∃ p, p.Prime ∧ m ≤ p ∧ p < hi := by
  intro k
  induction k with
  | zero => intro m h; simp [srch] at h
  | succ k ih =>
    intro m h
    unfold srch at h
    split_ifs at h with h1 h2
    · exact ⟨m, (isPr_iff m).mp h2, le_rfl, by omega⟩
    · obtain ⟨p, hp, h3, h4⟩ := ih (m + 1) h
      exact ⟨p, hp, by omega, h4⟩

def run2 : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | k + 1, n, c =>
    if srch (2 * ((n + 1) * (c + bif isPr (n + 1) then 1 else 0))) (2 * (n * c) + 1)
      (2 * ((n + 1) * (c + bif isPr (n + 1) then 1 else 0))) = true
    then run2 k (n + 1) (c + bif isPr (n + 1) then 1 else 0) else none

lemma run2_ok : ∀ k n c', run2 k n (Nat.primeCounting n) = some c' →
    Nat.primeCounting (n + k) = c' ∧
    ∀ m, n ≤ m → m < n + k → ∃ p : ℕ, p.Prime ∧ 2 * a m < p ∧ p < 2 * a (m + 1) := by
  intro k
  induction k with
  | zero => intro n c' h; simp only [run2, Option.some.injEq] at h; exact ⟨h, fun m h1 h2 => by omega⟩
  | succ k ih =>
    intro n c' h
    simp only [run2, ← pi_succ] at h
    split_ifs at h with hs
    obtain ⟨h1, h2⟩ := ih (n + 1) c' h
    refine ⟨by rw [← h1]; ring_nf, fun m hm1 hm2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hm1 with h3 | h3
    · subst h3
      obtain ⟨p, hp, h4, h5⟩ := srch_sound _ _ _ hs
      exact ⟨p, hp, by unfold a; omega, by unfold a; omega⟩
    · exact h2 m (by omega) (by omega)

lemma run2_link (k n e c' : ℕ) (he : n + k = e) (h : run2 k n (Nat.primeCounting n) = some c') :
    Nat.primeCounting e = c' := by
  subst he; exact (run2_ok k n c' h).1



lemma chunk0 : run2 100 1 0 = some 26 := by decide +kernel

lemma chunk1 : run2 100 101 26 = some 46 := by decide +kernel

lemma chunk2 : run2 100 201 46 = some 62 := by decide +kernel

lemma chunk3 : run2 100 301 62 = some 79 := by decide +kernel

lemma chunk4 : run2 100 401 79 = some 95 := by decide +kernel

lemma chunk5 : run2 100 501 95 = some 110 := by decide +kernel

lemma chunk6 : run2 100 601 110 = some 126 := by decide +kernel

lemma chunk7 : run2 100 701 126 = some 139 := by decide +kernel

lemma chunk8 : run2 100 801 139 = some 154 := by decide +kernel

lemma chunk9 : run2 100 901 154 = some 168 := by decide +kernel

lemma chunk10 : run2 100 1001 168 = some 184 := by decide +kernel

lemma chunk11 : run2 100 1101 184 = some 197 := by decide +kernel

lemma chunk12 : run2 100 1201 197 = some 212 := by decide +kernel

lemma chunk13 : run2 100 1301 212 = some 222 := by decide +kernel

lemma chunk14 : run2 100 1401 222 = some 239 := by decide +kernel

lemma chunk15 : run2 100 1501 239 = some 252 := by decide +kernel

lemma chunk16 : run2 100 1601 252 = some 266 := by decide +kernel

lemma chunk17 : run2 100 1701 266 = some 279 := by decide +kernel

lemma chunk18 : run2 100 1801 279 = some 291 := by decide +kernel

lemma chunk19 : run2 100 1901 291 = some 303 := by decide +kernel

lemma chunk20 : run2 100 2001 303 = some 317 := by decide +kernel

lemma chunk21 : run2 100 2101 317 = some 327 := by decide +kernel

lemma chunk22 : run2 100 2201 327 = some 342 := by decide +kernel

lemma chunk23 : run2 100 2301 342 = some 357 := by decide +kernel

lemma chunk24 : run2 100 2401 357 = some 367 := by decide +kernel

lemma chunk25 : run2 100 2501 367 = some 378 := by decide +kernel

lemma chunk26 : run2 100 2601 378 = some 393 := by decide +kernel

lemma chunk27 : run2 100 2701 393 = some 408 := by decide +kernel

lemma chunk28 : run2 100 2801 408 = some 419 := by decide +kernel

lemma chunk29 : run2 100 2901 419 = some 431 := by decide +kernel

lemma finite_part : ∀ n, 1 ≤ n → n ≤ 3000 →
    ∃ p : ℕ, p.Prime ∧ 2 * a n < p ∧ p < 2 * a (n + 1) := by
  intro n h1 h2
  have e0 : Nat.primeCounting 1 = 0 := by decide
  by_cases c0 : n < 101
  · exact (run2_ok _ _ _ (by rw [e0]; exact chunk0)).2 n (by omega) (by omega)
  have e1 : Nat.primeCounting 101 = 26 := run2_link 100 1 101 26 rfl (by rw [e0]; exact chunk0)
  by_cases c1 : n < 201
  · exact (run2_ok _ _ _ (by rw [e1]; exact chunk1)).2 n (by omega) (by omega)
  have e2 : Nat.primeCounting 201 = 46 := run2_link 100 101 201 46 rfl (by rw [e1]; exact chunk1)
  by_cases c2 : n < 301
  · exact (run2_ok _ _ _ (by rw [e2]; exact chunk2)).2 n (by omega) (by omega)
  have e3 : Nat.primeCounting 301 = 62 := run2_link 100 201 301 62 rfl (by rw [e2]; exact chunk2)
  by_cases c3 : n < 401
  · exact (run2_ok _ _ _ (by rw [e3]; exact chunk3)).2 n (by omega) (by omega)
  have e4 : Nat.primeCounting 401 = 79 := run2_link 100 301 401 79 rfl (by rw [e3]; exact chunk3)
  by_cases c4 : n < 501
  · exact (run2_ok _ _ _ (by rw [e4]; exact chunk4)).2 n (by omega) (by omega)
  have e5 : Nat.primeCounting 501 = 95 := run2_link 100 401 501 95 rfl (by rw [e4]; exact chunk4)
  by_cases c5 : n < 601
  · exact (run2_ok _ _ _ (by rw [e5]; exact chunk5)).2 n (by omega) (by omega)
  have e6 : Nat.primeCounting 601 = 110 := run2_link 100 501 601 110 rfl (by rw [e5]; exact chunk5)
  by_cases c6 : n < 701
  · exact (run2_ok _ _ _ (by rw [e6]; exact chunk6)).2 n (by omega) (by omega)
  have e7 : Nat.primeCounting 701 = 126 := run2_link 100 601 701 126 rfl (by rw [e6]; exact chunk6)
  by_cases c7 : n < 801
  · exact (run2_ok _ _ _ (by rw [e7]; exact chunk7)).2 n (by omega) (by omega)
  have e8 : Nat.primeCounting 801 = 139 := run2_link 100 701 801 139 rfl (by rw [e7]; exact chunk7)
  by_cases c8 : n < 901
  · exact (run2_ok _ _ _ (by rw [e8]; exact chunk8)).2 n (by omega) (by omega)
  have e9 : Nat.primeCounting 901 = 154 := run2_link 100 801 901 154 rfl (by rw [e8]; exact chunk8)
  by_cases c9 : n < 1001
  · exact (run2_ok _ _ _ (by rw [e9]; exact chunk9)).2 n (by omega) (by omega)
  have e10 : Nat.primeCounting 1001 = 168 := run2_link 100 901 1001 168 rfl (by rw [e9]; exact chunk9)
  by_cases c10 : n < 1101
  · exact (run2_ok _ _ _ (by rw [e10]; exact chunk10)).2 n (by omega) (by omega)
  have e11 : Nat.primeCounting 1101 = 184 := run2_link 100 1001 1101 184 rfl (by rw [e10]; exact chunk10)
  by_cases c11 : n < 1201
  · exact (run2_ok _ _ _ (by rw [e11]; exact chunk11)).2 n (by omega) (by omega)
  have e12 : Nat.primeCounting 1201 = 197 := run2_link 100 1101 1201 197 rfl (by rw [e11]; exact chunk11)
  by_cases c12 : n < 1301
  · exact (run2_ok _ _ _ (by rw [e12]; exact chunk12)).2 n (by omega) (by omega)
  have e13 : Nat.primeCounting 1301 = 212 := run2_link 100 1201 1301 212 rfl (by rw [e12]; exact chunk12)
  by_cases c13 : n < 1401
  · exact (run2_ok _ _ _ (by rw [e13]; exact chunk13)).2 n (by omega) (by omega)
  have e14 : Nat.primeCounting 1401 = 222 := run2_link 100 1301 1401 222 rfl (by rw [e13]; exact chunk13)
  by_cases c14 : n < 1501
  · exact (run2_ok _ _ _ (by rw [e14]; exact chunk14)).2 n (by omega) (by omega)
  have e15 : Nat.primeCounting 1501 = 239 := run2_link 100 1401 1501 239 rfl (by rw [e14]; exact chunk14)
  by_cases c15 : n < 1601
  · exact (run2_ok _ _ _ (by rw [e15]; exact chunk15)).2 n (by omega) (by omega)
  have e16 : Nat.primeCounting 1601 = 252 := run2_link 100 1501 1601 252 rfl (by rw [e15]; exact chunk15)
  by_cases c16 : n < 1701
  · exact (run2_ok _ _ _ (by rw [e16]; exact chunk16)).2 n (by omega) (by omega)
  have e17 : Nat.primeCounting 1701 = 266 := run2_link 100 1601 1701 266 rfl (by rw [e16]; exact chunk16)
  by_cases c17 : n < 1801
  · exact (run2_ok _ _ _ (by rw [e17]; exact chunk17)).2 n (by omega) (by omega)
  have e18 : Nat.primeCounting 1801 = 279 := run2_link 100 1701 1801 279 rfl (by rw [e17]; exact chunk17)
  by_cases c18 : n < 1901
  · exact (run2_ok _ _ _ (by rw [e18]; exact chunk18)).2 n (by omega) (by omega)
  have e19 : Nat.primeCounting 1901 = 291 := run2_link 100 1801 1901 291 rfl (by rw [e18]; exact chunk18)
  by_cases c19 : n < 2001
  · exact (run2_ok _ _ _ (by rw [e19]; exact chunk19)).2 n (by omega) (by omega)
  have e20 : Nat.primeCounting 2001 = 303 := run2_link 100 1901 2001 303 rfl (by rw [e19]; exact chunk19)
  by_cases c20 : n < 2101
  · exact (run2_ok _ _ _ (by rw [e20]; exact chunk20)).2 n (by omega) (by omega)
  have e21 : Nat.primeCounting 2101 = 317 := run2_link 100 2001 2101 317 rfl (by rw [e20]; exact chunk20)
  by_cases c21 : n < 2201
  · exact (run2_ok _ _ _ (by rw [e21]; exact chunk21)).2 n (by omega) (by omega)
  have e22 : Nat.primeCounting 2201 = 327 := run2_link 100 2101 2201 327 rfl (by rw [e21]; exact chunk21)
  by_cases c22 : n < 2301
  · exact (run2_ok _ _ _ (by rw [e22]; exact chunk22)).2 n (by omega) (by omega)
  have e23 : Nat.primeCounting 2301 = 342 := run2_link 100 2201 2301 342 rfl (by rw [e22]; exact chunk22)
  by_cases c23 : n < 2401
  · exact (run2_ok _ _ _ (by rw [e23]; exact chunk23)).2 n (by omega) (by omega)
  have e24 : Nat.primeCounting 2401 = 357 := run2_link 100 2301 2401 357 rfl (by rw [e23]; exact chunk23)
  by_cases c24 : n < 2501
  · exact (run2_ok _ _ _ (by rw [e24]; exact chunk24)).2 n (by omega) (by omega)
  have e25 : Nat.primeCounting 2501 = 367 := run2_link 100 2401 2501 367 rfl (by rw [e24]; exact chunk24)
  by_cases c25 : n < 2601
  · exact (run2_ok _ _ _ (by rw [e25]; exact chunk25)).2 n (by omega) (by omega)
  have e26 : Nat.primeCounting 2601 = 378 := run2_link 100 2501 2601 378 rfl (by rw [e25]; exact chunk25)
  by_cases c26 : n < 2701
  · exact (run2_ok _ _ _ (by rw [e26]; exact chunk26)).2 n (by omega) (by omega)
  have e27 : Nat.primeCounting 2701 = 393 := run2_link 100 2601 2701 393 rfl (by rw [e26]; exact chunk26)
  by_cases c27 : n < 2801
  · exact (run2_ok _ _ _ (by rw [e27]; exact chunk27)).2 n (by omega) (by omega)
  have e28 : Nat.primeCounting 2801 = 408 := run2_link 100 2701 2801 408 rfl (by rw [e27]; exact chunk27)
  by_cases c28 : n < 2901
  · exact (run2_ok _ _ _ (by rw [e28]; exact chunk28)).2 n (by omega) (by omega)
  have e29 : Nat.primeCounting 2901 = 419 := run2_link 100 2801 2901 419 rfl (by rw [e28]; exact chunk28)
  by_cases c29 : n < 3001
  · exact (run2_ok _ _ _ (by rw [e29]; exact chunk29)).2 n (by omega) (by omega)
  omega

end X

theorem OMA.solution : OMA.R_oeis_a128913_R1.H1 := X.finite_part
