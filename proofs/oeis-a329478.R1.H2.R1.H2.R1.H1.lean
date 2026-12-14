import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1

-- Step oeis-a329478.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a329478.R1.H2.R1.H2.R1 (Paket A + T2), bundled from the
-- modules h4, h2a, b12/t2 (comments stripped). Credit: @MK-Henry
section
namespace OMA.H4
open Polynomial
noncomputable def FF {B : Type*} [CommRing B] (u : ℕ → ℤ) (M : ℕ) : B[X] :=
  ∑ n ∈ Finset.range M, C ((u n : ℤ) : B) * X ^ n
noncomputable def Lp {B : Type*} [CommRing B] (f : B[X]) : B[X] :=
  (1 - 11 * X - X ^ 2) * (X * derivative (X * derivative f))
    - (11 * X + 2 * X ^ 2) * (X * derivative f) - (3 * X + X ^ 2) * f
lemma coeff_theta {B : Type*} [CommRing B] (f : B[X]) (n : ℕ) :
    (X * derivative f).coeff n = (n : B) * f.coeff n := by
  rcases n with _ | n
  · rw [coeff_X_mul_zero]; simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring
lemma coeff_X_mul_one {B : Type*} [CommRing B] (p : B[X]) : (X * p).coeff 1 = p.coeff 0 :=
  coeff_X_mul p 0
lemma Lp_eq {B : Type*} [CommRing B] (f : B[X]) :
    Lp f = X * derivative (X * derivative f)
      - X * (C 11 * (X * derivative (X * derivative f)) + C 11 * (X * derivative f) + C 3 * f)
      - X ^ 2 * (X * derivative (X * derivative f) + C 2 * (X * derivative f) + f) := by
  rw [C_ofNat, C_ofNat, C_ofNat]
  unfold Lp
  ring
theorem coeff_Lp_zero {B : Type*} [CommRing B] (f : B[X]) : (Lp f).coeff 0 = 0 := by
  rw [Lp_eq, coeff_sub, coeff_sub, coeff_X_mul_zero, coeff_X_mul_zero, coeff_X_pow_mul']
  simp
theorem coeff_Lp_one {B : Type*} [CommRing B] (f : B[X]) :
    (Lp f).coeff 1 = f.coeff 1 - 3 * f.coeff 0 := by
  rw [Lp_eq, coeff_sub, coeff_sub, coeff_theta, coeff_theta, coeff_X_mul_one, coeff_X_pow_mul']
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  simp [coeff_theta]
theorem coeff_Lp_add_two {B : Type*} [CommRing B] (f : B[X]) (n : ℕ) :
    (Lp f).coeff (n + 2) = ((n : B) + 2) ^ 2 * f.coeff (n + 2)
      - (11 * (n : B) ^ 2 + 33 * n + 25) * f.coeff (n + 1) - ((n : B) + 1) ^ 2 * f.coeff n := by
  rw [Lp_eq, coeff_sub, coeff_sub, coeff_theta, coeff_theta, coeff_X_pow_mul,
    show n + 2 = (n + 1) + 1 from rfl, coeff_X_mul]
  rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul]
  simp only [coeff_theta]
  push_cast
  ring
lemma coeff_FF {B : Type*} [CommRing B] (u : ℕ → ℤ) (N n : ℕ) :
    (FF u N : B[X]).coeff n = if n < N then ((u n : ℤ) : B) else 0 := by
  unfold FF
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hn
      exact absurd (Finset.mem_range.2 h) hn
  · apply Finset.sum_eq_zero
    intro b hb
    have hnb : n ≠ b := by
      intro e
      subst e
      exact h (Finset.mem_range.1 hb)
    simp [coeff_C_mul, coeff_X_pow, hnb]
theorem Lp_FF {B : Type*} [CommRing B] (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n) (M : ℕ) :
    Lp (FF u (M + 1) : B[X])
      = -(((M : B[X]) + 1) ^ 2 * X ^ (M + 1) * (C ((u (M + 1) : ℤ) : B) + C ((u M : ℤ) : B) * X)) := by
  have hR : -(((M : B[X]) + 1) ^ 2 * X ^ (M + 1) * (C ((u (M + 1) : ℤ) : B) + C ((u M : ℤ) : B) * X))
      = -(C ((((M : B) + 1) ^ 2) * ((u (M + 1) : ℤ) : B)) * X ^ (M + 1))
        - C ((((M : B) + 1) ^ 2) * ((u M : ℤ) : B)) * X ^ (M + 2) := by
    rw [← map_natCast (C : B →+* B[X]) M]
    simp only [map_mul, map_pow, map_add, map_one]
    ring
  rw [hR]
  ext n
  rw [coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  match n with
  | 0 =>
    rw [coeff_Lp_zero, if_neg (by omega : ¬ (0 = M + 1)), if_neg (by omega : ¬ (0 = M + 2))]
    simp
  | 1 =>
    rw [coeff_Lp_one, coeff_FF, coeff_FF]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; norm_num [hu0, hu1]
    · rw [if_pos (by omega : 1 < M + 1), if_pos (by omega : 0 < M + 1),
        if_neg (by omega : ¬ (1 = M + 1)), if_neg (by omega : ¬ (1 = M + 2)), hu0, hu1]
      norm_num
  | m + 2 =>
    rw [coeff_Lp_add_two, coeff_FF, coeff_FF, coeff_FF]
    have hB : ((m : B) + 2) ^ 2 * ((u (m + 2) : ℤ) : B)
        = (11 * (m : B) ^ 2 + 33 * m + 25) * ((u (m + 1) : ℤ) : B)
          + ((m : B) + 1) ^ 2 * ((u m : ℤ) : B) := by
      have := congrArg (Int.cast : ℤ → B) (hur m)
      push_cast at this
      exact this
    rcases lt_or_ge (m + 2) (M + 1) with h1 | h1
    · rw [if_pos h1, if_pos (by omega : m + 1 < M + 1), if_pos (by omega : m < M + 1),
        if_neg (by omega : ¬ (m + 2 = M + 1)), if_neg (by omega : ¬ (m + 2 = M + 2))]
      linear_combination hB
    rcases eq_or_lt_of_le h1 with h2 | h2
    · have hM : M = m + 1 := by omega
      rw [if_neg (by omega : ¬ (m + 2 < M + 1)), if_pos (by omega : m + 1 < M + 1),
        if_pos (by omega : m < M + 1), if_pos (by omega : m + 2 = M + 1),
        if_neg (by omega : ¬ (m + 2 = M + 2))]
      have hu' : ((u (M + 1) : ℤ) : B) = ((u (m + 2) : ℤ) : B) := by subst hM; rfl
      have hMB : (M : B) = (m : B) + 1 := by rw [hM, Nat.cast_succ]
      rw [hu', hMB]
      linear_combination hB
    rcases eq_or_lt_of_le (show M + 2 ≤ m + 2 by omega) with h3 | h3
    · have hM : M = m := by omega
      rw [if_neg (by omega : ¬ (m + 2 < M + 1)), if_neg (by omega : ¬ (m + 1 < M + 1)),
        if_pos (by omega : m < M + 1), if_neg (by omega : ¬ (m + 2 = M + 1)),
        if_pos (by omega : m + 2 = M + 2), hM]
      ring
    · rw [if_neg (by omega : ¬ (m + 2 < M + 1)), if_neg (by omega : ¬ (m + 1 < M + 1)),
        if_neg (by omega : ¬ (m < M + 1)), if_neg (by omega : ¬ (m + 2 = M + 1)),
        if_neg (by omega : ¬ (m + 2 = M + 2))]
      ring
theorem isUnit_natCast_of_lt {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (i : ℕ) (hi0 : 0 < i) (hi : i < p) : IsUnit (i : B) := by
  have hcop : Nat.Coprime p i :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hi0 hi)
  have h := Nat.gcd_eq_gcd_ab p i
  rw [Nat.Coprime.gcd_eq_one hcop] at h
  have h2 := congrArg (Int.cast : ℤ → B) h
  push_cast at h2
  rw [hpB, zero_mul, zero_add] at h2
  exact IsUnit.of_mul_eq_one _ h2.symm
lemma seq_lemma {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0) (u : ℕ → ℤ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (s : ℕ → B) (h1 : s 1 = 3 * s 0)
    (hrec : ∀ j, j + 2 < p → ((j : B) + 2) ^ 2 * s (j + 2)
      = (11 * (j : B) ^ 2 + 33 * j + 25) * s (j + 1) + ((j : B) + 1) ^ 2 * s j) :
    ∀ j, j < p → s j = s 0 * ((u j : ℤ) : B) := by
  have key : ∀ j, j + 1 < p → s j = s 0 * ((u j : ℤ) : B)
      ∧ s (j + 1) = s 0 * ((u (j + 1) : ℤ) : B) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by rw [hu0, Int.cast_one, mul_one], ?_⟩
      show s 1 = s 0 * ((u 1 : ℤ) : B)
      rw [h1, hu1, Int.cast_ofNat]; ring
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨ih2, ?_⟩
      have hr := hrec j (by omega)
      have hU : IsUnit (((j : B) + 2) ^ 2) := by
        have := isUnit_natCast_of_lt p hp hpB (j + 2) (by omega) (by omega)
        push_cast at this
        exact this.pow 2
      have hb := congrArg (Int.cast : ℤ → B) (hur j)
      push_cast at hb
      apply hU.mul_left_cancel
      rw [show j + 1 + 1 = j + 2 from rfl, hr, ih1, ih2]
      linear_combination (-(s 0)) * hb
  intro j hj
  rcases j with _ | j
  · exact (key 0 (by have := hp.two_le; omega)).1
  · exact (key j (by omega)).2
theorem sol_coeff {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (G : B[X]) (hL : Lp G = 0) (q j : ℕ) (hj : j < p) :
    G.coeff (q * p + j) = G.coeff (q * p) * ((u j : ℤ) : B) := by
  have hrec : ∀ j, j + 2 < p → ((j : B) + 2) ^ 2 * G.coeff (q * p + (j + 2))
      = (11 * (j : B) ^ 2 + 33 * j + 25) * G.coeff (q * p + (j + 1))
        + ((j : B) + 1) ^ 2 * G.coeff (q * p + j) := by
    intro j _
    have h := coeff_Lp_add_two G (q * p + j)
    rw [hL, coeff_zero] at h
    have hqp : ((q * p + j : ℕ) : B) = (j : B) := by push_cast; simp [hpB]
    rw [hqp] at h
    rw [show q * p + (j + 2) = q * p + j + 2 by ring, show q * p + (j + 1) = q * p + j + 1 by ring]
    linear_combination (-1 : B) * h
  have h1 : G.coeff (q * p + 1) = 3 * G.coeff (q * p) := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      have h := coeff_Lp_one G
      rw [hL, coeff_zero] at h
      simp only [zero_mul, zero_add]
      linear_combination (-1 : B) * h
    · have hpos : 0 < q * p := Nat.mul_pos hq hp.pos
      obtain ⟨k, hk⟩ : ∃ k, q * p = k + 1 := ⟨q * p - 1, by omega⟩
      have h := coeff_Lp_add_two G k
      have hk1 : ((k + 1 : ℕ) : B) = 0 := by
        rw [← hk]; push_cast; rw [hpB, mul_zero]
      push_cast at hk1
      have hkB : (k : B) = -1 := by linear_combination hk1
      rw [hL, coeff_zero, hkB] at h
      rw [hk, show k + 1 + 1 = k + 2 from rfl]
      linear_combination (-1 : B) * h
  exact seq_lemma p hp hpB u hu0 hu1 hur (fun j => G.coeff (q * p + j)) h1 hrec j hj
theorem sol_Lp {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (G : B[X]) (hdeg : G.natDegree ≤ 2 * p - 1) (hL : Lp G = 0) :
    G = (C (G.coeff 0) + C (G.coeff p) * X ^ p) * FF u p := by
  have hp2 := hp.two_le
  ext n
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [coeff_FF]
  rcases lt_or_ge n p with h1 | h1
  · rw [if_pos h1, if_neg (by omega : ¬ p ≤ n), mul_zero, add_zero]
    have := sol_coeff p hp hpB u hu0 hu1 hur G hL 0 n h1
    simpa using this
  · rw [if_neg (by omega : ¬ n < p), if_pos h1, mul_zero, zero_add]
    rcases lt_or_ge n (2 * p) with h2 | h2
    · rw [if_pos (by omega : n - p < p)]
      have := sol_coeff p hp hpB u hu0 hu1 hur G hL 1 (n - p) (by omega)
      rw [one_mul, show p + (n - p) = n by omega] at this
      exact this
    · rw [if_neg (by omega : ¬ n - p < p), mul_zero]
      apply coeff_eq_zero_of_natDegree_lt
      omega
theorem FF_three {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : B) = 3) (hu2p : ((u (2 * p) : ℤ) : B) = 19) :
    (FF u (3 * p) : B[X]) = FF u p * (1 + 3 * X ^ p + 19 * X ^ (2 * p)) := by
  have hp2 := hp.two_le
  have hM : 3 * p = (3 * p - 1) + 1 := by omega
  have hpX : (p : B[X]) = 0 := by rw [← map_natCast (C : B →+* B[X]) p, hpB, map_zero]
  have hL : Lp (FF u (3 * p) : B[X]) = 0 := by
    rw [hM, Lp_FF u hu0 hu1 hur (3 * p - 1)]
    have h3 : ((3 * p - 1 : ℕ) : B[X]) + 1 = 0 := by
      have e : ((3 * p - 1 : ℕ) : B[X]) + 1 = ((3 * p - 1 + 1 : ℕ) : B[X]) := (Nat.cast_succ _).symm
      rw [e, ← hM]; push_cast; rw [hpX, mul_zero]
    rw [h3]; simp
  have hs := sol_coeff p hp hpB u hu0 hu1 hur (FF u (3 * p) : B[X]) hL
  have hR : (FF u p : B[X]) * (1 + 3 * X ^ p + 19 * X ^ (2 * p))
      = FF u p + C 3 * (X ^ p * FF u p) + C 19 * (X ^ (2 * p) * FF u p) := by
    rw [C_ofNat, C_ofNat]; ring
  rw [hR]
  ext n
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [coeff_FF]
  rcases lt_or_ge n p with h1 | h1
  · rw [if_pos (by omega : n < 3 * p), if_pos h1, if_neg (by omega : ¬ p ≤ n),
      if_neg (by omega : ¬ 2 * p ≤ n)]
    ring
  rcases lt_or_ge n (2 * p) with h2 | h2
  · rw [if_pos (by omega : n < 3 * p), if_neg (by omega : ¬ n < p), if_pos h1,
      if_pos (by omega : n - p < p), if_neg (by omega : ¬ 2 * p ≤ n)]
    have h := hs 1 (n - p) (by omega)
    rw [one_mul, show p + (n - p) = n by omega, coeff_FF, coeff_FF,
      if_pos (by omega : n < 3 * p), if_pos (by omega : p < 3 * p), hup] at h
    rw [h]; ring
  rcases lt_or_ge n (3 * p) with h3 | h3
  · rw [if_pos h3, if_neg (by omega : ¬ n < p), if_pos h1, if_neg (by omega : ¬ n - p < p),
      if_pos h2, if_pos (by omega : n - 2 * p < p)]
    have h := hs 2 (n - 2 * p) (by omega)
    rw [show 2 * p + (n - 2 * p) = n by omega, coeff_FF, coeff_FF,
      if_pos h3, if_pos (by omega : 2 * p < 3 * p), hu2p] at h
    rw [h]; ring
  · rw [if_neg (by omega : ¬ n < 3 * p), if_neg (by omega : ¬ n < p), if_pos h1,
      if_neg (by omega : ¬ n - p < p), if_pos h2, if_neg (by omega : ¬ n - 2 * p < p)]
    ring
theorem u_reflect {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (n : ℕ) (hn : n < p) :
    ((u (p - 1 - n) : ℤ) : B) = (-1) ^ n * ((u (p - 1) : ℤ) : B) * ((u n : ℤ) : B) := by
  have hp2 := hp.two_le
  have h1 : (-1 : B) ^ 1 * ((u (p - 1 - 1) : ℤ) : B)
      = 3 * ((-1 : B) ^ 0 * ((u (p - 1 - 0) : ℤ) : B)) := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    have h := congrArg (Int.cast : ℤ → B) (hur k)
    push_cast at h
    have hkB : (k : B) = -2 := by
      have e : ((k + 2 : ℕ) : B) = 0 := by rw [← hk]; exact hpB
      push_cast at e
      linear_combination e
    rw [hkB] at h
    rw [show p - 1 - 1 = k by omega, show p - 1 - 0 = k + 1 by omega]
    linear_combination h
  have hrec : ∀ j, j + 2 < p → ((j : B) + 2) ^ 2 * ((-1 : B) ^ (j + 2) * ((u (p - 1 - (j + 2)) : ℤ) : B))
      = (11 * (j : B) ^ 2 + 33 * j + 25) * ((-1 : B) ^ (j + 1) * ((u (p - 1 - (j + 1)) : ℤ) : B))
        + ((j : B) + 1) ^ 2 * ((-1 : B) ^ j * ((u (p - 1 - j) : ℤ) : B)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, p = k + j + 3 := ⟨p - j - 3, by omega⟩
    have h := congrArg (Int.cast : ℤ → B) (hur k)
    push_cast at h
    have hkB : (k : B) = -((j : B) + 3) := by
      have e : ((k + j + 3 : ℕ) : B) = 0 := by rw [← hk]; exact hpB
      push_cast at e
      linear_combination e
    rw [hkB] at h
    rw [show p - 1 - (j + 2) = k by omega, show p - 1 - (j + 1) = k + 1 by omega,
      show p - 1 - j = k + 2 by omega]
    linear_combination (-(-1 : B) ^ j) * h
  have key := seq_lemma p hp hpB u hu0 hu1 hur
    (fun m => (-1 : B) ^ m * ((u (p - 1 - m) : ℤ) : B)) h1 hrec n hn
  simp only [pow_zero, one_mul, Nat.sub_zero] at key
  have hsq : ((-1 : B) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1 : B) ^ n) * key - ((u (p - 1 - n) : ℤ) : B) * hsq
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def inv2 (p m : ℕ) : ℤ := (((((m : ZMod p))⁻¹) ^ 2 : ZMod p).val : ℤ)
noncomputable def thz (p : ℕ) (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 5
  | (n + 2) => inv2 p (n + 2) * ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * thz p u (n + 1)
      + ((n : ℤ) + 1) ^ 2 * thz p u n - 2 * ((n : ℤ) + 2) * u (n + 2)
      + (22 * (n : ℤ) + 33) * u (n + 1) + 2 * ((n : ℤ) + 1) * u n)
lemma thz_zero (p : ℕ) (u : ℕ → ℤ) : thz p u 0 = 0 := by
  first
  | rfl
  | simp [thz]
lemma thz_one (p : ℕ) (u : ℕ → ℤ) : thz p u 1 = 5 := by
  first
  | rfl
  | simp [thz]
lemma thz_add_two (p : ℕ) (u : ℕ → ℤ) (n : ℕ) :
    thz p u (n + 2) = inv2 p (n + 2) * ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * thz p u (n + 1)
      + ((n : ℤ) + 1) ^ 2 * thz p u n - 2 * ((n : ℤ) + 2) * u (n + 2)
      + (22 * (n : ℤ) + 33) * u (n + 1) + 2 * ((n : ℤ) + 1) * u n) := by
  first
  | rfl
  | rw [thz]
  | simp only [thz]
lemma inv2_spec (p : ℕ) (hp : p.Prime) (m : ℕ) (hm0 : 0 < m) (hm : m < p) :
    (p : ℤ) ∣ ((m : ℕ) : ℤ) ^ 2 * inv2 p m - 1 := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hm' : ((m : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hm0 h) (by omega)
  have h2 : (((inv2 p m : ℤ)) : ZMod p) = ((m : ZMod p))⁻¹ ^ 2 := by
    simp only [inv2, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one, h2, ← mul_pow,
    mul_inv_cancel₀ hm', one_pow, sub_self]
lemma thz_rel (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (n : ℕ) (hn : n + 2 < p) :
    (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * thz p u (n + 2)
      - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * thz p u (n + 1)
        + ((n : ℤ) + 1) ^ 2 * thz p u n - 2 * ((n : ℤ) + 2) * u (n + 2)
        + (22 * (n : ℤ) + 33) * u (n + 1) + 2 * ((n : ℤ) + 1) * u n) := by
  have key : ∀ R : ℤ, (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * (inv2 p (n + 2) * R) - R := by
    intro R
    obtain ⟨c, hc⟩ := inv2_spec p hp (n + 2) (by omega) hn
    push_cast at hc
    exact ⟨c * R, by linear_combination R * hc⟩
  rw [thz_add_two p u n]
  exact key _
lemma unit_aux {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (m : ℕ) (hm0 : 0 < m) (hm : m < p) : ∃ x : B, (m : B) * x = 1 := by
  have hnd : ¬ p ∣ m := fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  have hc : Nat.Coprime m (p ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hnd))
  have h := Nat.gcd_eq_gcd_ab m (p ^ 2)
  rw [hc.gcd_eq_one] at h
  refine ⟨(Nat.gcdA m (p ^ 2) : B), ?_⟩
  have h' := congrArg (Int.cast : ℤ → B) h
  push_cast at h'
  linear_combination -h' - (Nat.gcdB m (p ^ 2) : B) * hpp
lemma cancel_aux {B : Type*} [CommRing B] (m e x D : B) (hx : m * x = 1) (he2 : e ^ 2 = 0)
    (hD : (m + e) ^ 2 * D = 0) : D = 0 := by
  linear_combination (x * (1 - x * e)) ^ 2 * hD
    - (x * (1 - x * e) * (m + e) + 1) * D * (1 - x * e) * hx
    + (x * (1 - x * e) * (m + e) + 1) * D * x ^ 2 * he2
theorem shift_lemma {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (a : B) (s : ℕ → B)
    (h1 : (1 + ((p : ℕ) : B) * a) ^ 2 * s 1 = (3 + 11 * (((p : ℕ) : B) * a)) * s 0)
    (hrec : ∀ j, j + 2 < p → ((j : B) + 2 + ((p : ℕ) : B) * a) ^ 2 * s (j + 2)
      = (11 * ((j : B) + ((p : ℕ) : B) * a) ^ 2 + 33 * ((j : B) + ((p : ℕ) : B) * a) + 25) * s (j + 1)
        + ((j : B) + 1 + ((p : ℕ) : B) * a) ^ 2 * s j) :
    ∀ j, j < p → s j = s 0 * (((u j : ℤ) : B) + ((p : ℕ) : B) * a * ((thz p u j : ℤ) : B)) := by
  have hPe : ((p : ℕ) : B) * (((p : ℕ) : B) * a) = 0 := by
    rw [← mul_assoc, ← sq, hpp, zero_mul]
  have he2 : (((p : ℕ) : B) * a) ^ 2 = 0 := by
    rw [mul_pow, hpp, zero_mul]
  generalize ((p : ℕ) : B) * a = e at h1 hrec hPe he2 ⊢
  have C0 : s 0 = s 0 * (((u 0 : ℤ) : B) + e * ((thz p u 0 : ℤ) : B)) := by
    rw [hu0, thz_zero]
    simp
  have aux : ∀ j, j + 1 < p →
      (s j = s 0 * (((u j : ℤ) : B) + e * ((thz p u j : ℤ) : B))) ∧
      (s (j + 1) = s 0 * (((u (j + 1) : ℤ) : B) + e * ((thz p u (j + 1) : ℤ) : B))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨C0, ?_⟩
      show s 1 = s 0 * (((u 1 : ℤ) : B) + e * ((thz p u 1 : ℤ) : B))
      rw [hu1, thz_one]
      push_cast
      linear_combination (1 - 2 * e) * h1 + ((3 + 2 * e) * s 1 - 22 * s 0) * he2
    | succ j ih =>
      intro hj
      obtain ⟨IH0, IH1⟩ := ih (by omega)
      refine ⟨IH1, ?_⟩
      show s (j + 2) = s 0 * (((u (j + 2) : ℤ) : B) + e * ((thz p u (j + 2) : ℤ) : B))
      have hr := hrec j (by omega)
      have hurB := congrArg (Int.cast : ℤ → B) (hur j)
      push_cast at hurB
      obtain ⟨K, hK⟩ := thz_rel p hp u j (by omega)
      have hkB := congrArg (Int.cast : ℤ → B) hK
      push_cast at hkB
      obtain ⟨x, hx⟩ := unit_aux p hp hpp (j + 2) (by omega) (by omega)
      push_cast at hx
      have hD : ((j : B) + 2 + e) ^ 2
          * (s (j + 2) - s 0 * (((u (j + 2) : ℤ) : B) + e * ((thz p u (j + 2) : ℤ) : B))) = 0 := by
        linear_combination hr + (11 * ((j : B) + e) ^ 2 + 33 * ((j : B) + e) + 25) * IH1
          + ((j : B) + 1 + e) ^ 2 * IH0 - s 0 * hurB - s 0 * e * hkB
          + s 0 * (((22 * (j : B) + 33) * ((thz p u (j + 1) : ℤ) : B) + 11 * ((u (j + 1) : ℤ) : B)
              + 2 * ((j : B) + 1) * ((thz p u j : ℤ) : B) + ((u j : ℤ) : B)
              - 2 * ((j : B) + 2) * ((thz p u (j + 2) : ℤ) : B) - ((u (j + 2) : ℤ) : B))
            + e * (11 * ((thz p u (j + 1) : ℤ) : B) + ((thz p u j : ℤ) : B)
              - ((thz p u (j + 2) : ℤ) : B))) * he2
          - s 0 * (K : B) * hPe
      exact sub_eq_zero.mp (cancel_aux ((j : B) + 2) e x _ hx he2 hD)
  intro j hj
  cases j with
  | zero => exact C0
  | succ i => exact (aux i hj).2
lemma dvd_of_zmod_sq (p : ℕ) (hp : p.Prime) (z : ℤ)
    (h : ((p : ℕ) : ZMod (p ^ 2)) * ((z : ℤ) : ZMod (p ^ 2)) = 0) : (p : ℤ) ∣ z := by
  have h' : (((p : ℤ) * z : ℤ) : ZMod (p ^ 2)) = 0 := by exact_mod_cast h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_pow, sq] at h'
  exact (mul_dvd_mul_iff_left hp0).mp h'
theorem u_reflect_sq {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (n : ℕ) (hn : n < p) :
    (-1 : B) ^ n * ((u (p - 1 - n) : ℤ) : B)
      = ((u n : ℤ) : B) - ((p : ℕ) : B) * ((thz p u n : ℤ) : B) := by
  have hp2 := hp.two_le
  have h1 : (1 + ((p : ℕ) : B) * (-1)) ^ 2 * ((-1 : B) ^ 1 * ((u (p - 1 - 1) : ℤ) : B))
      = (3 + 11 * (((p : ℕ) : B) * (-1))) * ((-1 : B) ^ 0 * ((u (p - 1 - 0) : ℤ) : B)) := by
    have hur' := hur (p - 2)
    rw [show p - 2 + 2 = p by omega, show p - 2 + 1 = p - 1 by omega] at hur'
    rw [show p - 1 - 1 = p - 2 by omega, show p - 1 - 0 = p - 1 by omega]
    have hq : p - 2 + 2 = p := by omega
    generalize p - 2 = q at hur' hq ⊢
    have hurB := congrArg (Int.cast : ℤ → B) hur'
    push_cast at hurB
    have hqB := congrArg (Nat.cast : ℕ → B) hq
    push_cast at hqB
    have hpp' := hpp
    rw [← hqB] at hpp' ⊢
    linear_combination hurB + (11 * ((u (p - 1) : ℤ) : B) - ((u p : ℤ) : B)) * hpp'
  have hrec : ∀ j, j + 2 < p →
      ((j : B) + 2 + ((p : ℕ) : B) * (-1)) ^ 2 * ((-1 : B) ^ (j + 2) * ((u (p - 1 - (j + 2)) : ℤ) : B))
        = (11 * ((j : B) + ((p : ℕ) : B) * (-1)) ^ 2 + 33 * ((j : B) + ((p : ℕ) : B) * (-1)) + 25)
            * ((-1 : B) ^ (j + 1) * ((u (p - 1 - (j + 1)) : ℤ) : B))
          + ((j : B) + 1 + ((p : ℕ) : B) * (-1)) ^ 2 * ((-1 : B) ^ j * ((u (p - 1 - j) : ℤ) : B)) := by
    intro j hj
    rw [show p - 1 - (j + 2) = p - 3 - j by omega, show p - 1 - (j + 1) = p - 3 - j + 1 by omega,
      show p - 1 - j = p - 3 - j + 2 by omega]
    have hur' := hur (p - 3 - j)
    have hmm : p - 3 - j + 3 + j = p := by omega
    generalize p - 3 - j = m at hur' hmm ⊢
    have hurB := congrArg (Int.cast : ℤ → B) hur'
    push_cast at hurB
    have hmB := congrArg (Nat.cast : ℕ → B) hmm
    push_cast at hmB
    rw [← hmB]
    linear_combination -(-1 : B) ^ j * hurB
  have hs := shift_lemma (B := B) p hp hpp u hu0 hu1 hur (-1)
    (fun n => (-1 : B) ^ n * ((u (p - 1 - n) : ℤ) : B)) h1 hrec n hn
  simp only [Nat.sub_zero] at hs
  linear_combination hs + (((u n : ℤ) : B) - ((p : ℕ) : B) * ((thz p u n : ℤ) : B)) * hup1
lemma even_pred_of_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Even (p - 1) := by
  rcases hp.eq_two_or_odd' with h2 | ho
  · exact absurd h2 hp2
  · obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
theorem thz_reflect (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (n : ℕ) (hn : n < p) :
    (p : ℤ) ∣ thz p u n + (-1) ^ n * thz p u (p - 1 - n) := by
  have hpp : ((p : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hn' : p - 1 - n < p := by omega
  have h1 := u_reflect_sq (B := ZMod (p ^ 2)) p hp hpp u hu0 hu1 hur hup1z n hn
  have h2 := u_reflect_sq (B := ZMod (p ^ 2)) p hp hpp u hu0 hu1 hur hup1z (p - 1 - n) hn'
  rw [show p - 1 - (p - 1 - n) = n by omega] at h2
  have hev := even_pred_of_prime p hp hp2
  have hpow : (-1 : ZMod (p ^ 2)) ^ n * (-1) ^ (p - 1 - n) = 1 := by
    rw [← pow_add, show n + (p - 1 - n) = p - 1 by omega, hev.neg_one_pow]
  apply dvd_of_zmod_sq p hp
  push_cast
  linear_combination h1 + (-1 : ZMod (p ^ 2)) ^ n * h2 - ((u n : ℤ) : ZMod (p ^ 2)) * hpow
theorem thz_pred (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    (p : ℤ) ∣ thz p u (p - 1) := by
  have hpp : ((p : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hp1 : p - 1 < p := by have := hp.two_le; omega
  have h := u_reflect_sq (B := ZMod (p ^ 2)) p hp hpp u hu0 hu1 hur hup1z (p - 1) hp1
  have hev := even_pred_of_prime p hp hp2
  rw [Nat.sub_self, hev.neg_one_pow, hu0, hup1z] at h
  apply dvd_of_zmod_sq p hp
  push_cast at h
  linear_combination h
end OMA.H4
end
section
namespace OMA.H4
section Core
variable {A : Type*} [CommRing A]
def IsDer (D : A →+ A) : Prop := ∀ a b, D (a * b) = a * D b + D a * b
lemma IsDer.one {D : A →+ A} (hD : IsDer D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  linear_combination -h
lemma IsDer.natCast {D : A →+ A} (hD : IsDer D) (n : ℕ) : D (n : A) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, hD.one, add_zero]
lemma IsDer.ofNat {D : A →+ A} (hD : IsDer D) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : A) = 0 := by
  rw [← Nat.cast_ofNat]; exact hD.natCast n
lemma IsDer.natCast_mul {D : A →+ A} (hD : IsDer D) (n : ℕ) (a : A) : D ((n : A) * a) = (n : A) * D a := by
  rw [hD, hD.natCast]; ring
lemma IsDer.sq {D : A →+ A} (hD : IsDer D) (a : A) : D (a ^ 2) = 2 * a * D a := by
  rw [pow_two, hD]; ring
end Core
section Trinomial
open Polynomial
variable {R : Type*} [CommRing R]
noncomputable def Tc (β γ : R) (n : ℕ) : R := ((X ^ 2 + C β * X + C γ : R[X]) ^ n).coeff n
lemma Tc_zero (β γ : R) : Tc β γ 0 = 1 := by simp [Tc]
lemma Tc_one (β γ : R) : Tc β γ 1 = β := by
  simp [Tc, coeff_X, coeff_C, coeff_X_pow]
lemma Tc_rec (β γ : R) (k : ℕ) :
    ((k : R) + 2) * Tc β γ (k + 2) - (2 * (k : R) + 3) * β * Tc β γ (k + 1)
      + ((k : R) + 1) * (β ^ 2 - 4 * γ) * Tc β γ k = 0 := by
  set F : R[X] := X ^ 2 + C β * X + C γ with hF
  set G : R[X] := F ^ (k + 1) * (X ^ 2 - C γ) with hG
  have hd : derivative G
      = (((k + 1 : ℕ) : R[X]) * F ^ k * (2 * X + C β)) * (X ^ 2 - C γ) + F ^ (k + 1) * (2 * X) := by
    rw [hG, derivative_mul, derivative_pow, hF]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_X,
      derivative_C, Nat.add_sub_cancel]
    simp only [map_add, map_one, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have key : X * derivative G - (((k + 2 : ℕ) : R[X])) * G
      = ((k + 2 : ℕ) : R[X]) * F ^ (k + 2) - (C ((2 * (k : R) + 3) * β)) * (X * F ^ (k + 1))
        + C (((k : R) + 1) * (β ^ 2 - 4 * γ)) * (X ^ 2 * F ^ k) := by
    rw [hd, hG]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_natCast, map_one, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    rw [hF]
    ring
  have hc := congrArg (fun q : R[X] => q.coeff (k + 2)) key
  have c1 : (X * derivative G).coeff (k + 2) = G.coeff (k + 2) * (((k + 1 : ℕ) : R) + 1) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, coeff_derivative]
  have c2 : (((k + 2 : ℕ) : R[X]) * G).coeff (k + 2) = ((k + 2 : ℕ) : R) * G.coeff (k + 2) :=
    coeff_natCast_mul
  have c3 : (((k + 2 : ℕ) : R[X]) * F ^ (k + 2)).coeff (k + 2) = ((k + 2 : ℕ) : R) * Tc β γ (k + 2) := by
    rw [coeff_natCast_mul, Tc, ← hF]
  have c4 : (C ((2 * (k : R) + 3) * β) * (X * F ^ (k + 1))).coeff (k + 2)
      = ((2 * (k : R) + 3) * β) * Tc β γ (k + 1) := by
    rw [coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, Tc, ← hF]
  have c5 : (C (((k : R) + 1) * (β ^ 2 - 4 * γ)) * (X ^ 2 * F ^ k)).coeff (k + 2)
      = (((k : R) + 1) * (β ^ 2 - 4 * γ)) * Tc β γ k := by
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega, Tc, ← hF]
  simp only [coeff_sub, coeff_add] at hc
  rw [c1, c2, c3, c4, c5] at hc
  push_cast at hc
  linear_combination -hc
lemma Tc_map {S : Type*} [CommRing S] (f : R →+* S) (β γ : R) (n : ℕ) :
    f (Tc β γ n) = Tc (f β) (f γ) n := by
  simp only [Tc]
  rw [← coeff_map]
  simp [Polynomial.map_pow]
lemma Tc_scale (l β γ : R) (n : ℕ) : l ^ n * Tc (l * β) (l ^ 2 * γ) n = l ^ (2 * n) * Tc β γ n := by
  have h1 : (X ^ 2 + C (l * β) * X + C (l ^ 2 * γ) : R[X]).comp (C l * X)
      = C (l ^ 2) * (X ^ 2 + C β * X + C γ) := by
    simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, map_mul, map_pow]
    ring
  have h2 : ((X ^ 2 + C (l * β) * X + C (l ^ 2 * γ) : R[X]) ^ n).comp (C l * X)
      = C (l ^ (2 * n)) * (X ^ 2 + C β * X + C γ) ^ n := by
    rw [pow_comp, h1, mul_pow, ← map_pow, ← pow_mul]
  have h3 := congrArg (fun q : R[X] => q.coeff n) h2
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at h3
  rw [Tc, Tc]
  linear_combination h3
lemma Tc_two (β γ : R) : 2 * Tc β γ 2 = 2 * (β ^ 2 + 2 * γ) := by
  have h := Tc_rec β γ 0
  rw [Tc_one, Tc_zero] at h
  push_cast at h
  linear_combination h
variable [IsDomain R] [CharZero R]
lemma Tc_der {D : R →+ R} (hD : IsDer D) (β γ : R) (n : ℕ) :
    2 * γ * D (Tc β γ (n + 1))
      = ((n : R) + 1) * (D γ * Tc β γ (n + 1) + (2 * γ * D β - β * D γ) * Tc β γ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp only [zero_add, Tc_one, Tc_zero, Nat.cast_zero]
      ring
    · have h2 : Tc β γ 2 = β ^ 2 + 2 * γ := by
        have h := Tc_two β γ
        exact mul_left_cancel₀ (two_ne_zero) h
      have hd2 : D (β ^ 2 + 2 * γ) = 2 * β * D β + 2 * D γ := by
        rw [map_add, hD.sq, hD, hD.ofNat]; ring
      simp only [zero_add, Nat.reduceAdd, h2, Tc_one, hd2, Nat.cast_one]
      ring
    · have P1 := ih n (by omega)
      have P2 := ih (n + 1) (by omega)
      have r0 := Tc_rec β γ n
      have r1 := Tc_rec β γ (n + 1)
      set a0 := Tc β γ n
      set a1 := Tc β γ (n + 1)
      set a2 := Tc β γ (n + 1 + 1)
      set a3 := Tc β γ (n + 1 + 1 + 1)
      have e1 : (((n + 3 : ℕ) : R)) * a3
          = (((2 * n + 5 : ℕ) : R)) * (β * a2) - (((n + 2 : ℕ) : R)) * ((β * β - 4 * γ) * a1) := by
        push_cast at r1 ⊢
        linear_combination r1
      have e2 := congrArg D e1
      have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
      simp only [h', map_sub, hD.natCast, hD.ofNat] at e2
      have key : (((n : R) + 3)) * (2 * γ * D a3)
          = ((n : R) + 3) * ((((n + 1 + 1 : ℕ) : R) + 1) * (D γ * a3 + (2 * γ * D β - β * D γ) * a2)) := by
        push_cast at e2 r0 r1 P2 ⊢
        linear_combination (2 * γ) * e2 + (2 * (n : R) + 5) * β * P2
          - ((n : R) + 2) * (β * β - 4 * γ) * P1
          - ((n : R) + 2) * (2 * γ * D β - β * D γ) * r0
          - ((n : R) + 3) * D γ * r1
      have hn : ((n : R) + 3) ≠ 0 := by
        have : ((n + 3 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at this
        exact this
      exact mul_left_cancel₀ hn key
end Trinomial
end OMA.H4
end
section
namespace OMA.H4
section Kern
variable {R : Type*} [CommRing R]
lemma IsDer.pow' {D : R →+ R} (hD : IsDer D) (a : R) (k : ℕ) : D (a ^ k) = (k : R) * a ^ (k - 1) * D a := by
  induction k with
  | zero => simp [hD.one]
  | succ k ih =>
    rw [pow_succ, hD, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
def phi (t : R) : R := 1 - 11 * t - t ^ 2
def ee (X y : R) : R := 1 + y * X
def bh (X y : R) : R := (X + y) * (1 - y * X) - 22 * y * X
def ch (X y : R) : R := y * X * phi X * phi y
def Lt (D : R →+ R) (X y m f : R) : R :=
  phi X * (ee X y ^ 2 * (X * D (X * D f)) - 2 * m * y * X * ee X y * (X * D f)
      + (m ^ 2 * y ^ 2 * X ^ 2 - m * y * X) * f)
    - (11 * X + 2 * X ^ 2) * (ee X y ^ 2 * (X * D f) - m * y * X * ee X y * f)
    - (3 * X + X ^ 2) * ee X y ^ 2 * f
set_option maxHeartbeats 0 in
lemma stern_alg (X y nn a b0 T2 U V W : R)
    (E0 : 2 * ch X y * U = (nn + 1) * (y * (1 - 22 * X - 3 * X ^ 2) * phi y * a
      + (2 * ch X y * (1 - 2 * X * y - y ^ 2 - 22 * y) - bh X y * (y * (1 - 22 * X - 3 * X ^ 2) * phi y)) * b0))
    (E1 : 2 * ch X y * (bh X y ^ 2 - 4 * ch X y) * W
      = nn * (y * (1 - 22 * X - 3 * X ^ 2) * phi y) * (bh X y ^ 2 - 4 * ch X y) * b0
        + (2 * ch X y * (1 - 2 * X * y - y ^ 2 - 22 * y) - bh X y * (y * (1 - 22 * X - 3 * X ^ 2) * phi y))
          * ((2 * nn + 1) * bh X y * b0 - (nn + 1) * a))
    (E2 : 2 * (y * (1 - 22 * X - 3 * X ^ 2) * phi y) * U + 2 * ch X y * V
      = (nn + 1) * (y * (-22 - 6 * X) * phi y * a + y * (1 - 22 * X - 3 * X ^ 2) * phi y * U
        + (y * (1 - 22 * X - 3 * X ^ 2) * phi y * (1 - 2 * X * y - y ^ 2 - 22 * y) + 2 * ch X y * (-2 * y)
            - bh X y * (y * (-22 - 6 * X) * phi y)) * b0
        + (2 * ch X y * (1 - 2 * X * y - y ^ 2 - 22 * y) - bh X y * (y * (1 - 22 * X - 3 * X ^ 2) * phi y)) * W))
    (E3 : (nn + 2) * T2 = (2 * nn + 3) * bh X y * a - (nn + 1) * (bh X y ^ 2 - 4 * ch X y) * b0) :
    4 * ch X y ^ 2 * (bh X y ^ 2 - 4 * ch X y)
      * ((phi X * (ee X y ^ 2 * (X * (X * V + U)) - 2 * (2 * nn + 3) * y * X * ee X y * (X * U)
            + ((2 * nn + 3) ^ 2 * y ^ 2 * X ^ 2 - (2 * nn + 3) * y * X) * a)
          - (11 * X + 2 * X ^ 2) * (ee X y ^ 2 * (X * U) - (2 * nn + 3) * y * X * ee X y * a)
          - (3 * X + X ^ 2) * ee X y ^ 2 * a)
        - -X * ((nn + 2) ^ 2 * T2 + (11 * (nn + 1) ^ 2 + 11 * (nn + 1) + 3) * ee X y ^ 2 * a
            - (nn + 1) ^ 2 * ee X y ^ 4 * b0)) = 0 := by
  simp only [bh, ch, phi, ee] at *
  linear_combination (X^2*y*(-X + y)^2*(X*y + 1)^3*(X^2 + 11*X - 1)*(y^2 + 11*y - 1)*(5*X^3*nn*y + 9*X^3*y + 66*X^2*nn*y - 3*X^2*nn + 110*X^2*y - 3*X^2 - 7*X*nn*y - 22*X*nn - 11*X*y - 22*X + nn + 1)) * E0
    + (-X^2*y*(-X + y)*(X^2 + 1)*(nn + 1)*(X*y + 1)^3*(X^2 + 11*X - 1)*(y^2 + 11*y - 1)) * E1
    + (-2*X^3*y*(-X + y)^2*(X*y + 1)^4*(X^2 + 11*X - 1)^2*(y^2 + 11*y - 1)) * E2
    + (4*X^3*y^2*(-X + y)^2*(nn + 2)*(X*y + 1)^2*(X^2 + 11*X - 1)^2*(y^2 + 11*y - 1)^2) * E3
lemma Tc_der' [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (β γ : R) (n : ℕ) :
    2 * γ * (β ^ 2 - 4 * γ) * D (Tc β γ n)
      = (n : R) * D γ * (β ^ 2 - 4 * γ) * Tc β γ n
        + (2 * γ * D β - β * D γ) * ((2 * (n : R) + 1) * β * Tc β γ n - ((n : R) + 1) * Tc β γ (n + 1)) := by
  rcases n with _ | m
  · simp only [Tc_zero, Tc_one, hD.one, zero_add, Nat.cast_zero]
    ring
  · have P := Tc_der hD β γ m
    have r := Tc_rec β γ m
    push_cast
    linear_combination (β ^ 2 - 4 * γ) * P + (2 * γ * D β - β * D γ) * r
lemma Tc_der2 [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (β γ : R) (n : ℕ) :
    2 * D γ * D (Tc β γ (n + 1)) + 2 * γ * D (D (Tc β γ (n + 1)))
      = ((n : R) + 1) * (D (D γ) * Tc β γ (n + 1) + D γ * D (Tc β γ (n + 1))
        + (D γ * D β + 2 * γ * D (D β) - β * D (D γ)) * Tc β γ n
        + (2 * γ * D β - β * D γ) * D (Tc β γ n)) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have e := congrArg D (Tc_der hD β γ n)
  simp only [h', map_add, map_sub, hD.natCast, hD.ofNat, hD.one] at e
  linear_combination e
theorem stern_succ [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1)
    (hy : D y = 0) (hc : ch X y ≠ 0) (hΔ : bh X y ^ 2 - 4 * ch X y ≠ 0) (n : ℕ) :
    Lt D X y (2 * (n : R) + 3) (Tc (bh X y) (ch X y) (n + 1))
      = -X * (((n : R) + 2) ^ 2 * Tc (bh X y) (ch X y) (n + 2)
          + (11 * ((n : R) + 1) ^ 2 + 11 * ((n : R) + 1) + 3) * ee X y ^ 2 * Tc (bh X y) (ch X y) (n + 1)
          - ((n : R) + 1) ^ 2 * ee X y ^ 4 * Tc (bh X y) (ch X y) n) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have hdb : D (bh X y) = 1 - 2 * X * y - y ^ 2 - 22 * y := by
    unfold bh
    simp only [map_add, map_sub, h', hX, hy, hD.ofNat, hD.one]
    ring
  have hphiy : D (phi y) = 0 := by
    unfold phi
    simp only [map_sub, h', hD.pow', hy, hD.ofNat, hD.one]
    ring
  have hphiX : D (phi X) = -11 - 2 * X := by
    unfold phi
    simp only [map_sub, h', hD.pow', hX, hD.ofNat, hD.one, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have hdc : D (ch X y) = y * (1 - 22 * X - 3 * X ^ 2) * phi y := by
    unfold ch
    simp only [h', hX, hy, hphiy, hphiX]
    unfold phi
    ring
  have hddb : D (1 - 2 * X * y - y ^ 2 - 22 * y) = -2 * y := by
    simp only [map_sub, h', hD.pow', hX, hy, hD.ofNat, hD.one]
    ring
  have hddc : D (y * (1 - 22 * X - 3 * X ^ 2) * phi y) = y * (-22 - 6 * X) * phi y := by
    simp only [map_sub, h', hD.pow', hX, hy, hphiy, hD.ofNat, hD.one, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have E0 := Tc_der hD (bh X y) (ch X y) n
  have E1 := Tc_der' hD (bh X y) (ch X y) n
  have E2 := Tc_der2 hD (bh X y) (ch X y) n
  have E3 := Tc_rec (bh X y) (ch X y) n
  rw [hdb, hdc] at E0 E1
  rw [hdb, hdc, hddb, hddc] at E2
  have hθ : D (X * D (Tc (bh X y) (ch X y) (n + 1)))
      = X * D (D (Tc (bh X y) (ch X y) (n + 1))) + D (Tc (bh X y) (ch X y) (n + 1)) := by
    rw [h', hX]; ring
  have key := stern_alg X y (n : R) (Tc (bh X y) (ch X y) (n + 1)) (Tc (bh X y) (ch X y) n)
    (Tc (bh X y) (ch X y) (n + 2)) (D (Tc (bh X y) (ch X y) (n + 1)))
    (D (D (Tc (bh X y) (ch X y) (n + 1)))) (D (Tc (bh X y) (ch X y) n))
    (by linear_combination E0) (by linear_combination E1) (by linear_combination E2)
    (by linear_combination E3)
  have hne : 4 * ch X y ^ 2 * (bh X y ^ 2 - 4 * ch X y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hΔ
  have h3 := (mul_eq_zero.mp key).resolve_left hne
  unfold Lt
  rw [hθ]
  linear_combination h3
theorem stern_zero {D : R →+ R} (hD : IsDer D) (X y : R) :
    Lt D X y 1 (Tc (bh X y) (ch X y) 0)
      = -X * (Tc (bh X y) (ch X y) 1 + 3 * ee X y ^ 2 * Tc (bh X y) (ch X y) 0) := by
  unfold Lt
  simp only [Tc_zero, Tc_one, hD.one, mul_zero, map_zero]
  unfold bh ee phi
  ring
theorem Lt_mul_ee {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1) (hy : D y = 0) (m f : R) :
    Lt D X y (m + 1) (ee X y * f) = ee X y * Lt D X y m f := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have he : D (ee X y) = y := by
    unfold ee
    simp only [map_add, h', hX, hy, hD.one]
    ring
  have h1 : D (ee X y * f) = ee X y * D f + y * f := by rw [h', he]
  have h2 : D (X * D (ee X y * f)) = X * (ee X y * D (D f) + 2 * y * D f) + (ee X y * D f + y * f) := by
    rw [h1, h', hX, map_add, h', h', he, hy]; ring
  have h3 : D (X * D f) = X * D (D f) + D f := by rw [h', hX]; ring
  unfold Lt
  rw [h2, h1, h3]
  unfold ee phi
  ring
lemma Lt_add {D : R →+ R} (X y m f g : R) : Lt D X y m (f + g) = Lt D X y m f + Lt D X y m g := by
  unfold Lt
  simp only [map_add, mul_add]
  ring
lemma Lt_int_mul {D : R →+ R} (hD : IsDer D) (X y m : R) (z : ℤ) (f : R) :
    Lt D X y m ((z : R) * f) = (z : R) * Lt D X y m f := by
  have hz : ∀ g : R, D ((z : R) * g) = (z : R) * D g := by
    intro g
    have hzz : D (z : R) = 0 := by
      rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
      · simpa using hD.natCast k
      · rw [Int.cast_neg, map_neg, Int.cast_natCast, hD.natCast, neg_zero]
    rw [hD, hzz]; ring
  unfold Lt
  rw [hz, show X * ((z : R) * D f) = (z : R) * (X * D f) by ring, hz]
  ring
end Kern
end OMA.H4
end
section
namespace OMA.H4
section IsoAlg
variable {R : Type*} [CommRing R]
def Xi (k ip : R) : R := k * (1 - k) ^ 2 * ip ^ 2
def dXi (k ip : R) : R := -2*ip^3*k^3 + 4*ip^3*k^2 - 2*ip^3*k + 3*ip^2*k^2 - 4*ip^2*k + ip^2
def ddXi (k ip : R) : R := 6*ip^4*k^3 - 12*ip^4*k^2 + 6*ip^4*k - 12*ip^3*k^2 + 16*ip^3*k - 4*ip^3 + 6*ip^2*k - 4*ip^2
def Xi2 (k im : R) : R := k ^ 2 * (1 + k) * im
def dXi2 (k im : R) : R := im^2*k^3 + im^2*k^2 + 3*im*k^2 + 2*im*k
def ddXi2 (k im : R) : R := 2*im^3*k^3 + 2*im^3*k^2 + 6*im^2*k^2 + 4*im^2*k + 6*im*k + 2*im
def Mu (k im : R) : R := (1 + k) ^ 2 * im
def dMu (k im : R) : R := im^2*k^2 + 2*im^2*k + im^2 + 2*im*k + 2*im
def ddMu (k im : R) : R := 2*im^3*k^2 + 4*im^3*k + 2*im^3 + 4*im^2*k + 4*im^2 + 2*im
def A2 (k : R) : R := k ^ 2 * (k - 1) * (k + 1) ^ 2 * (k ^ 2 - k - 1) * (k ^ 2 + 4 * k - 1)
def A1 (k : R) : R := k * (k + 1) * (3 * k ^ 6 + 10 * k ^ 5 + k ^ 4 - 36 * k ^ 3 + 5 * k ^ 2 + 10 * k - 1)
def A0 (k : R) : R := k * (k - 1) * (k ^ 2 + 4 * k - 1) * (k ^ 3 + k ^ 2 + 7 * k + 3)
def C1 (k im : R) : R := (k ^ 2 + 4 * k - 1) * (1 + k) ^ 4 * im
def C2 (k : R) : R := 4 * (1 + k) ^ 2 * (k ^ 2 - k - 1)
def W3 (k : R) : R := 19*k^9 + 152*k^8 + 529*k^7 + 1065*k^6 + 1159*k^5 + 1417*k^4 - 125*k^3 + 867*k^2 - 366*k + 147
set_option maxHeartbeats 0 in
lemma iso_I1 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * dXi k ip ^ 2 = C1 k im * (1 - 11 * (Xi k ip) - (Xi k ip) ^ 2) * (Xi k ip) ^ 2 := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (im*ip^7*k^17 - im*ip^7*k^16 - 14*im*ip^7*k^15 + 38*im*ip^7*k^14 - 9*im*ip^7*k^13 - 79*im*ip^7*k^12 + 92*im*ip^7*k^11 + 20*im*ip^7*k^10 - 97*im*ip^7*k^9 + 49*im*ip^7*k^8 + 18*im*ip^7*k^7 - 26*im*ip^7*k^6 + 9*im*ip^7*k^5 - im*ip^7*k^4 + im*ip^6*k^16 - 2*im*ip^6*k^15 - 12*im*ip^6*k^14 + 50*im*ip^6*k^13 - 59*im*ip^6*k^12 - 20*im*ip^6*k^11 + 112*im*ip^6*k^10 - 92*im*ip^6*k^9 - 5*im*ip^6*k^8 + 54*im*ip^6*k^7 - 36*im*ip^6*k^6 + 10*im*ip^6*k^5 - im*ip^6*k^4 + im*ip^5*k^15 + 8*im*ip^5*k^14 + 2*im*ip^5*k^13 - 84*im*ip^5*k^12 + 3*im*ip^5*k^11 + 384*im*ip^5*k^10 - 404*im*ip^5*k^9 - 216*im*ip^5*k^8 + 519*im*ip^5*k^7 - 168*im*ip^5*k^6 - 110*im*ip^5*k^5 + 76*im*ip^5*k^4 - 11*im*ip^5*k^3 + im*ip^4*k^14 + 7*im*ip^4*k^13 - 5*im*ip^4*k^12 - 79*im*ip^4*k^11 + 82*im*ip^4*k^10 + 302*im*ip^4*k^9 - 706*im*ip^4*k^8 + 490*im*ip^4*k^7 + 29*im*ip^4*k^6 - 197*im*ip^4*k^5 + 87*im*ip^4*k^4 - 11*im*ip^4*k^3 + im*ip^3*k^13 + 6*im*ip^3*k^12 - 12*im*ip^3*k^11 - 71*im*ip^3*k^10 + 158*im*ip^3*k^9 + 160*im*ip^3*k^8 - 876*im*ip^3*k^7 + 1342*im*ip^3*k^6 - 1303*im*ip^3*k^5 + 1122*im*ip^3*k^4 - 1040*im*ip^3*k^3 + 1025*im*ip^3*k^2 - 1024*im*ip^3*k + 1024*im*ip^3 + im*ip^2*k^12 + 5*im*ip^2*k^11 - 17*im*ip^2*k^10 - 54*im*ip^2*k^9 + 212*im*ip^2*k^8 - 52*im*ip^2*k^7 - 824*im*ip^2*k^6 + 2166*im*ip^2*k^5 - 3469*im*ip^2*k^4 + 4591*im*ip^2*k^3 - 5631*im*ip^2*k^2 + 6656*im*ip^2*k - 7680*im*ip^2 + im*ip*k^11 + 4*im*ip*k^10 - 21*im*ip*k^9 - 33*im*ip*k^8 + 245*im*ip*k^7 - 297*im*ip*k^6 - 527*im*ip*k^5 + 2693*im*ip*k^4 - 6162*im*ip*k^3 + 10753*im*ip*k^2 - 16384*im*ip*k + 23040*im*ip + im*k^10 + 3*im*k^9 - 24*im*k^8 - 9*im*k^7 + 254*im*k^6 - 551*im*k^5 + 24*im*k^4 + 2669*im*k^3 - 8831*im*k^2 + 19584*im*k - 35968*im + 4*ip^5*k^14 - 4*ip^5*k^13 - 52*ip^5*k^12 + 144*ip^5*k^11 - 88*ip^5*k^10 - 120*ip^5*k^9 + 184*ip^5*k^8 - 48*ip^5*k^7 - 44*ip^5*k^6 + 28*ip^5*k^5 - 4*ip^5*k^4 - 8*ip^4*k^13 - 4*ip^4*k^12 + 112*ip^4*k^11 - 140*ip^4*k^10 - 196*ip^4*k^9 + 508*ip^4*k^8 - 292*ip^4*k^7 - 68*ip^4*k^6 + 124*ip^4*k^5 - 40*ip^4*k^4 + 4*ip^4*k^3 + ip^3*k^12 + 7*ip^3*k^11 - 5*ip^3*k^10 - 76*ip^3*k^9 + 82*ip^3*k^8 + 242*ip^3*k^7 - 634*ip^3*k^6 + 708*ip^3*k^5 - 595*ip^3*k^4 + 527*ip^3*k^3 - 513*ip^3*k^2 + 512*ip^3*k - 512*ip^3 + ip^2*k^11 + 6*ip^2*k^10 - 11*ip^2*k^9 - 65*ip^2*k^8 + 147*ip^2*k^7 + 95*ip^2*k^6 - 729*ip^2*k^5 + 1437*ip^2*k^4 - 2032*ip^2*k^3 + 2559*ip^2*k^2 - 3072*ip^2*k + 3584*ip^2 + ip*k^10 + 5*ip*k^9 - 16*ip*k^8 - 49*ip*k^7 + 196*ip*k^6 - 101*ip*k^5 - 628*ip*k^4 + 2065*ip*k^3 - 4097*ip*k^2 + 6656*ip*k - 9728*ip + k^9 + 4*k^8 - 20*k^7 - 29*k^6 + 225*k^5 - 326*k^4 - 302*k^3 + 2367*k^2 - 6464*k + 13120) * h1
    + (-k^9 - 4*k^8 + 20*k^7 + 29*k^6 - 225*k^5 + 326*k^4 + 302*k^3 - 2367*k^2 + 6464*k - 13120) * h2
    + (-512*ip^3 + 4096*ip^2 - 13312*ip + 22848) * h3
set_option maxHeartbeats 0 in
lemma iso_I2 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * ddXi k ip + A1 k * dXi k ip = C1 k im * ((1 - 11 * (Xi k ip) - (Xi k ip) ^ 2) * (Xi k ip) - (11 * (Xi k ip) + 2 * (Xi k ip) ^ 2) * (Xi k ip)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (3*im*ip^5*k^14 + 3*im*ip^5*k^13 - 39*im*ip^5*k^12 + 33*im*ip^5*k^11 + 78*im*ip^5*k^10 - 114*im*ip^5*k^9 - 30*im*ip^5*k^8 + 114*im*ip^5*k^7 - 33*im*ip^5*k^6 - 33*im*ip^5*k^5 + 21*im*ip^5*k^4 - 3*im*ip^5*k^3 + 3*im*ip^4*k^13 - 39*im*ip^4*k^11 + 72*im*ip^4*k^10 + 6*im*ip^4*k^9 - 120*im*ip^4*k^8 + 90*im*ip^4*k^7 + 24*im*ip^4*k^6 - 57*im*ip^4*k^5 + 24*im*ip^4*k^4 - 3*im*ip^4*k^3 + 3*im*ip^3*k^12 + 19*im*ip^3*k^11 + 30*im*ip^3*k^10 - 68*im*ip^3*k^9 - 278*im*ip^3*k^8 + 378*im*ip^3*k^7 + 240*im*ip^3*k^6 - 436*im*ip^3*k^5 + 27*im*ip^3*k^4 + 107*im*ip^3*k^3 - 22*im*ip^3*k^2 + 3*im*ip^2*k^11 + 16*im*ip^2*k^10 + 14*im*ip^2*k^9 - 82*im*ip^2*k^8 - 196*im*ip^2*k^7 + 574*im*ip^2*k^6 - 334*im*ip^2*k^5 - 102*im*ip^2*k^4 + 129*im*ip^2*k^3 - 22*im*ip^2*k^2 + 3*im*ip*k^10 + 13*im*ip*k^9 - 88*im*ip*k^7 - 114*im*ip*k^6 + 698*im*ip*k^5 - 1016*im*ip*k^4 + 912*im*ip*k^3 - 793*im*ip*k^2 + 769*im*ip*k - 768*im*ip + 3*im*k^9 + 10*im*k^8 - 10*im*k^7 - 78*im*k^6 - 36*im*k^5 + 734*im*k^4 - 1750*im*k^3 + 2662*im*k^2 - 3455*im*k + 4224*im + 6*ip^3*k^11 + 6*ip^3*k^10 - 72*ip^3*k^9 + 66*ip^3*k^8 + 72*ip^3*k^7 - 102*ip^3*k^6 + 30*ip^3*k^4 - 6*ip^3*k^3 - 12*ip^2*k^10 - 28*ip^2*k^9 + 88*ip^2*k^8 + 142*ip^2*k^7 - 374*ip^2*k^6 + 136*ip^2*k^5 + 100*ip^2*k^4 - 58*ip^2*k^3 + 6*ip^2*k^2 + 3*ip*k^9 + 16*ip*k^8 + 16*ip*k^7 - 72*ip*k^6 - 186*ip*k^5 + 512*ip*k^4 - 504*ip*k^3 + 408*ip*k^2 - 385*ip*k + 384*ip + 3*k^8 + 13*k^7 + 3*k^6 - 75*k^5 - 111*k^4 + 623*k^3 - 1127*k^2 + 1535*k - 1920) * h1
    + (-3*k^8 - 13*k^7 - 3*k^6 + 75*k^5 + 111*k^4 - 623*k^3 + 1127*k^2 - 1535*k + 1920) * h2
    + (384*ip - 2304) * h3
set_option maxHeartbeats 0 in
lemma iso_I3 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A0 k = -(C1 k im * (3 * (Xi k ip) + (Xi k ip) ^ 2)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (im*ip^3*k^11 + 3*im*ip^3*k^10 - 8*im*ip^3*k^9 - 8*im*ip^3*k^8 + 18*im*ip^3*k^7 + 6*im*ip^3*k^6 - 16*im*ip^3*k^5 + 5*im*ip^3*k^3 - im*ip^3*k^2 + im*ip^2*k^10 + 2*im*ip^2*k^9 - 10*im*ip^2*k^8 + 2*im*ip^2*k^7 + 16*im*ip^2*k^6 - 10*im*ip^2*k^5 - 6*im*ip^2*k^4 + 6*im*ip^2*k^3 - im*ip^2*k^2 + im*ip*k^9 + 4*im*ip*k^8 + 4*im*ip*k^7 + 16*im*ip*k^6 - 30*im*ip*k^5 - 28*im*ip*k^4 + 28*im*ip*k^3 + 8*im*ip*k^2 - 3*im*ip*k + im*k^8 + 3*im*k^7 + im*k^6 + 15*im*k^5 - 45*im*k^4 + 17*im*k^3 + 11*im*k^2 - 3*im*k) * h1
    + (-k^7 - 4*k^6 - 5*k^5 - 20*k^4 + 25*k^3 + 8*k^2 - 3*k) * h2
set_option maxHeartbeats 0 in
lemma iso_J1 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * (Mu k im) * dXi2 k im ^ 2 = C2 k * (1 - 11 * (Xi2 k im) - (Xi2 k im) ^ 2) * (Xi2 k im) ^ 2 := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (-im^4*k^16 - 9*im^4*k^15 - 27*im^4*k^14 - 26*im^4*k^13 + 32*im^4*k^12 + 108*im^4*k^11 + 116*im^4*k^10 + 58*im^4*k^9 + 9*im^4*k^8 - 3*im^4*k^7 - im^4*k^6 - 9*im^3*k^15 - 66*im^3*k^14 - 165*im^3*k^13 - 107*im^3*k^12 + 265*im^3*k^11 + 637*im^3*k^10 + 589*im^3*k^9 + 255*im^3*k^8 + 28*im^3*k^7 - 15*im^3*k^6 - 4*im^3*k^5 + 4*im^2*k^10 + 12*im^2*k^9 + 4*im^2*k^8 - 24*im^2*k^7 - 36*im^2*k^6 - 20*im^2*k^5 - 4*im^2*k^4) * h2
set_option maxHeartbeats 0 in
lemma iso_J2 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * (2 * dMu k im * dXi2 k im + (Mu k im) * ddXi2 k im) + A1 k * (Mu k im) * dXi2 k im = C2 k * ((1 - 11 * (Xi2 k im) - (Xi2 k im) ^ 2) * (Xi2 k im) - (11 * (Xi2 k im) + 2 * (Xi2 k im) ^ 2) * (Xi2 k im)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (-4*im^3*k^13 - 32*im^3*k^12 - 76*im^3*k^11 - 28*im^3*k^10 + 156*im^3*k^9 + 276*im^3*k^8 + 188*im^3*k^7 + 44*im^3*k^6 - 8*im^3*k^5 - 4*im^3*k^4 - 27*im^2*k^12 - 169*im^2*k^11 - 328*im^2*k^10 - 48*im^2*k^9 + 666*im^2*k^8 + 978*im^2*k^7 + 576*im^2*k^6 + 112*im^2*k^5 - 23*im^2*k^4 - 9*im^2*k^3 + 4*im*k^7 + 8*im*k^6 - 4*im*k^5 - 20*im*k^4 - 16*im*k^3 - 4*im*k^2) * h2
set_option maxHeartbeats 0 in
lemma iso_J3 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * ddMu k im + A1 k * dMu k im + A0 k * (Mu k im) = -(C2 k * (3 * (Xi2 k im) + (Xi2 k im) ^ 2)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (-2*im^2*k^10 - 14*im^2*k^9 - 24*im^2*k^8 + 10*im^2*k^7 + 68*im^2*k^6 + 70*im^2*k^5 + 24*im^2*k^4 - 2*im^2*k^3 - 2*im^2*k^2 - 9*im*k^9 - 46*im*k^8 - 66*im*k^7 + 16*im*k^6 + 122*im*k^5 + 110*im*k^4 + 34*im*k^3 - im*k) * h2
set_option maxHeartbeats 0 in
lemma iso_E3 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    (1 + 3 * (Xi k ip) + 19 * (Xi k ip) ^ 2) - (Mu k im) * (1 + 3 * (Xi2 k im) + 19 * (Xi2 k im) ^ 2) = -(k ^ 3 * W3 k * ip ^ 4 * im ^ 3) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (19*im^3*ip^3*k^11 + 133*im^3*ip^3*k^10 + 396*im^3*ip^3*k^9 + 669*im^3*ip^3*k^8 + 490*im^3*ip^3*k^7 + 927*im^3*ip^3*k^6 - 1052*im^3*ip^3*k^5 + 1919*im^3*ip^3*k^4 - 2285*im^3*ip^3*k^3 + 2432*im^3*ip^3*k^2 - 2432*im^3*ip^3*k + 2432*im^3*ip^3 + 19*im^3*ip^2*k^10 + 114*im^3*ip^2*k^9 + 282*im^3*ip^2*k^8 + 387*im^3*ip^2*k^7 + 103*im^3*ip^2*k^6 + 824*im^3*ip^2*k^5 - 1876*im^3*ip^2*k^4 + 3795*im^3*ip^2*k^3 - 6080*im^3*ip^2*k^2 + 8512*im^3*ip^2*k - 10944*im^3*ip^2 + 19*im^3*ip*k^9 + 95*im^3*ip*k^8 + 187*im^3*ip*k^7 + 200*im^3*ip*k^6 - 97*im^3*ip*k^5 + 921*im^3*ip*k^4 - 2797*im^3*ip*k^3 + 6592*im^3*ip*k^2 - 12672*im^3*ip*k + 21184*im^3*ip + 19*im^3*k^8 + 76*im^3*k^7 + 111*im^3*k^6 + 89*im^3*k^5 - 186*im^3*k^4 + 1107*im^3*k^3 - 3904*im^3*k^2 + 10496*im^3*k - 23168*im^3 + 19*ip^3*k^5 - 95*ip^3*k^4 + 209*ip^3*k^3 - 285*ip^3*k^2 + 304*ip^3*k - 304*ip^3 + 19*ip^2*k^4 - 114*ip^2*k^3 + 323*ip^2*k^2 - 608*ip^2*k + 912*ip^2 + 19*ip*k^3 - 130*ip*k^2 + 447*ip*k - 1052*ip + 19*k^2 - 149*k + 596) * h1
    + (3*im^2*k^5 - 10*im^2*k^4 + 195*im^2*k^3 - 912*im^2*k^2 + 2992*im^2*k - 7504*im^2 + 19*im*k^3 - 167*im*k^2 + 748*im*k - 2244*im - 19*k^2 + 149*k - 597) * h2
    + (-1216*im^2*ip^3 + 6080*im^2*ip^2 - 13024*im^2*ip + 15664*im^2 - 608*im*ip^3 + 2736*im*ip^2 - 5144*im*ip + 5260*im - 304*ip^3 + 1216*ip^2 - 1964*ip + 1648) * h3
end IsoAlg
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
section Pull
variable {R : Type*} [CommRing R]
lemma IsDer.intCast {D : R →+ R} (hD : IsDer D) (n : ℤ) : D (n : R) = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hD.natCast m
  · rw [Int.cast_neg, map_neg, Int.cast_natCast, hD.natCast, neg_zero]
noncomputable def ev (x : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) x
lemma ev_X (x : R) : ev x X = x := by simp [ev]
lemma ev_C (x : R) (a : ℤ) : ev x (C a) = (a : R) := by simp [ev]
lemma ev_monomial (x : R) (n : ℕ) (a : ℤ) : ev x (monomial n a) = (a : R) * x ^ n := by
  simp [ev, eval₂_monomial]
lemma ev_der {D : R →+ R} (hD : IsDer D) (x : R) (f : ℤ[X]) :
    D (ev x f) = ev x (derivative f) * D x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]; ring
  | monomial n a =>
    rw [derivative_monomial, ev_monomial, ev_monomial, hD, hD.intCast, hD.pow']
    push_cast
    ring
lemma der_inv_p {D : R →+ R} (hD : IsDer D) (k ip : R) (hk : D k = 1) (h1 : ip * (1 + k) = 1) :
    D ip = -ip ^ 2 := by
  have e := congrArg D h1
  rw [hD, hD.one, map_add, hD.one, hk] at e
  linear_combination ip * e - D ip * h1
lemma der_inv_m {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (h2 : im * (1 - k) = 1) :
    D im = im ^ 2 := by
  have e := congrArg D h2
  rw [hD, hD.one, map_sub, hD.one, hk] at e
  linear_combination im * e - D im * h2
lemma der_Xi {D : R →+ R} (hD : IsDer D) (k ip : R) (hk : D k = 1) (hip : D ip = -ip ^ 2) :
    D (Xi k ip) = dXi k ip := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Xi dXi
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, hip, hD.one, hD.ofNat]
  push_cast
  ring
lemma der_dXi {D : R →+ R} (hD : IsDer D) (k ip : R) (hk : D k = 1) (hip : D ip = -ip ^ 2) :
    D (dXi k ip) = ddXi k ip := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold dXi ddXi
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, hip, hD.one, hD.ofNat]
  push_cast
  ring
lemma der_Xi2 {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (Xi2 k im) = dXi2 k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Xi2 dXi2
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring
lemma der_dXi2 {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (dXi2 k im) = ddXi2 k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold dXi2 ddXi2
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring
lemma der_Mu {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (Mu k im) = dMu k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Mu dMu
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring
lemma der_dMu {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (dMu k im) = ddMu k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold dMu ddMu
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring
lemma ev_Lp (x : R) (f : ℤ[X]) :
    ev x (Lp f) = (1 - 11 * x - x ^ 2) * (x * (ev x (derivative f) + x * ev x (derivative (derivative f))))
      - (11 * x + 2 * x ^ 2) * (x * ev x (derivative f)) - (3 * x + x ^ 2) * ev x f := by
  unfold Lp
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, ev_X, derivative_mul, derivative_X,
    one_mul]
  try ring
theorem pull1 {D : R →+ R} (hD : IsDer D) (k ip im : R) (hk : D k = 1) (h1 : ip * (1 + k) = 1)
    (h2 : im * (1 - k) = 1) (f : ℤ[X]) :
    A2 k * D (D (ev (Xi k ip) f)) + A1 k * D (ev (Xi k ip) f) + A0 k * ev (Xi k ip) f
      = C1 k im * ev (Xi k ip) (Lp f) := by
  have hip := der_inv_p hD k ip hk h1
  have c1 := ev_der hD (Xi k ip) f
  have c2 := ev_der hD (Xi k ip) (derivative f)
  rw [der_Xi hD k ip hk hip] at c1 c2
  have e2 : D (D (ev (Xi k ip) f)) = ev (Xi k ip) (derivative f) * ddXi k ip
      + ev (Xi k ip) (derivative (derivative f)) * dXi k ip * dXi k ip := by
    rw [c1, hD, c2, der_dXi hD k ip hk hip]
  rw [e2, c1, ev_Lp]
  linear_combination (ev (Xi k ip) (derivative (derivative f))) * iso_I1 k ip im h1 h2
    + (ev (Xi k ip) (derivative f)) * iso_I2 k ip im h1 h2 + (ev (Xi k ip) f) * iso_I3 k ip im h1 h2
theorem pull2 {D : R →+ R} (hD : IsDer D) (k ip im : R) (hk : D k = 1) (h1 : ip * (1 + k) = 1)
    (h2 : im * (1 - k) = 1) (f : ℤ[X]) :
    A2 k * D (D (Mu k im * ev (Xi2 k im) f)) + A1 k * D (Mu k im * ev (Xi2 k im) f)
        + A0 k * (Mu k im * ev (Xi2 k im) f)
      = C2 k * ev (Xi2 k im) (Lp f) := by
  have him := der_inv_m hD k im hk h2
  have c1 := ev_der hD (Xi2 k im) f
  have c2 := ev_der hD (Xi2 k im) (derivative f)
  rw [der_Xi2 hD k im hk him] at c1 c2
  have e1 : D (Mu k im * ev (Xi2 k im) f)
      = Mu k im * (ev (Xi2 k im) (derivative f) * dXi2 k im) + dMu k im * ev (Xi2 k im) f := by
    rw [hD, c1, der_Mu hD k im hk him]
  have e2 : D (D (Mu k im * ev (Xi2 k im) f))
      = Mu k im * (ev (Xi2 k im) (derivative f) * ddXi2 k im
          + ev (Xi2 k im) (derivative (derivative f)) * dXi2 k im * dXi2 k im)
        + 2 * dMu k im * (ev (Xi2 k im) (derivative f) * dXi2 k im) + ddMu k im * ev (Xi2 k im) f := by
    rw [e1, map_add, hD, hD, hD, c2, c1, der_Mu hD k im hk him, der_dXi2 hD k im hk him,
      der_dMu hD k im hk him]
    ring
  rw [e2, e1, ev_Lp]
  linear_combination (ev (Xi2 k im) (derivative (derivative f))) * iso_J1 k ip im h1 h2
    + (ev (Xi2 k im) (derivative f)) * iso_J2 k ip im h1 h2 + (ev (Xi2 k im) f) * iso_J3 k ip im h1 h2
lemma mfrak_pow {D : R →+ R} (hD : IsDer D) (k : R) (hk : D k = 1) (i : ℕ) (g : R) :
    A2 k * D (D (k ^ (i + 1) * g)) + A1 k * D (k ^ (i + 1) * g) + A0 k * (k ^ (i + 1) * g)
      = k ^ (i + 1) * ((k - 1) * (k + 1) ^ 2 * (k ^ 2 - k - 1) * (k ^ 2 + 4 * k - 1)
            * (k ^ 2 * D (D g) + 2 * ((i : R) + 1) * k * D g + ((i : R) + 1) * (i : R) * g)
          + (k + 1) * (3 * k ^ 6 + 10 * k ^ 5 + k ^ 4 - 36 * k ^ 3 + 5 * k ^ 2 + 10 * k - 1)
            * (k * D g + ((i : R) + 1) * g)
          + k * ((k - 1) * (k ^ 2 + 4 * k - 1) * (k ^ 3 + k ^ 2 + 7 * k + 3)) * g) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have hp1 : D (k ^ (i + 1)) = ((i : R) + 1) * k ^ i := by
    rw [hD.pow', hk, Nat.add_sub_cancel, Nat.cast_succ]; ring
  have hp0 : D (k ^ i) * k = (i : R) * k ^ i := by
    rw [hD.pow', hk]
    rcases i with _ | l
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have d1 : D (k ^ (i + 1) * g) = k ^ (i + 1) * D g + ((i : R) + 1) * k ^ i * g := by
    rw [h', hp1]
  have d2 : D (D (k ^ (i + 1) * g))
      = k ^ (i + 1) * D (D g) + 2 * ((i : R) + 1) * k ^ i * D g + ((i : R) + 1) * D (k ^ i) * g := by
    rw [d1]
    simp only [map_add, h', hp1, hD.natCast, hD.one]
    ring
  rw [d2, d1]
  unfold A2 A1 A0
  linear_combination (((i : R) + 1) * ((k - 1) * (k + 1) ^ 2 * (k ^ 2 - k - 1) * (k ^ 2 + 4 * k - 1)) * k * g) * hp0
end Pull
section F4
noncomputable def dP : PowerSeries ℤ →+ PowerSeries ℤ :=
  AddMonoidHom.mk' (fun f => PowerSeries.derivative ℤ f)
    (fun a b => map_add (PowerSeries.derivative ℤ) a b)
lemma dP_apply (f : PowerSeries ℤ) : dP f = PowerSeries.derivative ℤ f := rfl
lemma isDer_dP : IsDer dP := by
  intro a b
  simp only [dP_apply, Derivation.leibniz, smul_eq_mul]
  ring
lemma dP_X : dP PowerSeries.X = 1 := by
  rw [dP_apply]; exact PowerSeries.derivative_X
noncomputable def ipP : PowerSeries ℤ := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
noncomputable def imP : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
lemma ipP_mul : ipP * (1 + PowerSeries.X) = 1 := by
  rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)
lemma imP_mul : imP * (1 - PowerSeries.X) = 1 := by
  rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)
theorem uniq (g : PowerSeries ℤ) (M : ℕ) (h0 : PowerSeries.constantCoeff g = 0)
    (hM : (PowerSeries.X : PowerSeries ℤ) ^ M ∣ A2 PowerSeries.X * dP (dP g)
      + A1 PowerSeries.X * dP g + A0 PowerSeries.X * g) :
    (PowerSeries.X : PowerSeries ℤ) ^ M ∣ g := by
  have key : ∀ j, j ≤ M → (PowerSeries.X : PowerSeries ℤ) ^ j ∣ g := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ i ih =>
      intro hj
      rcases i with _ | i
      · simpa using PowerSeries.X_dvd_iff.mpr h0
      · obtain ⟨g', hg'⟩ := ih (by omega)
        rw [hg', mfrak_pow isDer_dP PowerSeries.X dP_X i g'] at hM
        obtain ⟨c, hc⟩ := hM
        obtain ⟨n, hn⟩ : ∃ n, M = (i + 1) + (n + 1) := ⟨M - (i + 1) - 1, by omega⟩
        rw [hn, pow_add PowerSeries.X (i + 1) (n + 1),
          mul_assoc (PowerSeries.X ^ (i + 1)) (PowerSeries.X ^ (n + 1)) c] at hc
        have hE := mul_left_cancel₀ (pow_ne_zero (i + 1) (PowerSeries.X_ne_zero (R := ℤ))) hc
        have hcc := congrArg PowerSeries.constantCoeff hE
        have hc0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * c) = 0 := by
          rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero n), zero_mul]
        rw [hc0] at hcc
        simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, map_natCast,
          PowerSeries.constantCoeff_X] at hcc
        have hsq : ((i : ℤ) + 1) ^ 2 * PowerSeries.constantCoeff g' = 0 := by
          linear_combination -hcc
        have hg0 : PowerSeries.constantCoeff g' = 0 := by
          rcases mul_eq_zero.mp hsq with h | h
          · exact absurd h (pow_ne_zero 2 (by omega))
          · exact h
        obtain ⟨g'', hg''⟩ := PowerSeries.X_dvd_iff.mpr hg0
        exact ⟨g'', by rw [hg', hg'']; ring⟩
  exact key M le_rfl
end F4
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
section Basics
variable {R : Type*} [CommRing R]
def Fe (u : ℕ → ℤ) (M : ℕ) (x : R) : R := ∑ n ∈ Finset.range M, ((u n : ℤ) : R) * x ^ n
lemma ev_FF (x : R) (u : ℕ → ℤ) (M : ℕ) : ev x (FF u M : ℤ[X]) = Fe u M x := by
  unfold FF Fe
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [ev_X, ev_C]
lemma eval_FF (x : R) (u : ℕ → ℤ) (M : ℕ) : eval x (FF u M : R[X]) = Fe u M x := by
  unfold FF Fe
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul, eval_pow, eval_X, eval_C]
lemma ev_hom {R' : Type*} [CommRing R'] (Φ : R →+* R') (x : R) (f : ℤ[X]) : Φ (ev x f) = ev (Φ x) f := by
  unfold ev
  rw [coe_eval₂RingHom, coe_eval₂RingHom, hom_eval₂,
    show Φ.comp (Int.castRingHom R) = Int.castRingHom R' from RingHom.ext_int _ _]
lemma Xi_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (k ip : R) : Φ (Xi k ip) = Xi (Φ k) (Φ ip) := by
  unfold Xi
  simp only [map_mul, map_pow, map_sub, map_one]
lemma Xi2_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (k im : R) : Φ (Xi2 k im) = Xi2 (Φ k) (Φ im) := by
  unfold Xi2
  simp only [map_mul, map_pow, map_add, map_one]
lemma Mu_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (k im : R) : Φ (Mu k im) = Mu (Φ k) (Φ im) := by
  unfold Mu
  simp only [map_mul, map_pow, map_add, map_one]
lemma add_pow_p (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (a b : R) : (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
  rw [hr, hpR]
  ring
lemma sub_pow_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpR : (p : R) = 0) (a b : R) :
    (a - b) ^ p = a ^ p - b ^ p := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [sub_eq_add_neg, add_pow_p p hp hpR, hodd.neg_pow]
  ring
lemma Fe_three (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : R) = 3) (hu2p : ((u (2 * p) : ℤ) : R) = 19) (x : R) :
    Fe u (3 * p) x = Fe u p x * (1 + 3 * x ^ p + 19 * x ^ (2 * p)) := by
  have h := congrArg (eval x) (FF_three p hp hpR u hu0 hu1 hur hup hu2p)
  rw [eval_FF, eval_mul, eval_FF] at h
  rw [h]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
noncomputable def Pl1 (S : Type*) [CommRing S] (u : ℕ → ℤ) (p : ℕ) : S[X] :=
  ∑ n ∈ Finset.range p, ((u n : ℤ) : S[X]) * X ^ (2 * n) * (1 + X) ^ n * (1 - X) ^ (p - 1 - n)
noncomputable def Pl2 (S : Type*) [CommRing S] (u : ℕ → ℤ) (p : ℕ) : S[X] :=
  ∑ n ∈ Finset.range p, ((u n : ℤ) : S[X]) * X ^ n * (1 - X) ^ (2 * n) * (1 + X) ^ (2 * (p - 1 - n))
lemma Pl1_hom {S : Type*} [CommRing S] (ψ : S[X] →+* R) (k im : R) (hψ : ψ X = k)
    (h2 : im * (1 - k) = 1) (u : ℕ → ℤ) (p : ℕ) :
    ψ (Pl1 S u p) = (1 - k) ^ (p - 1) * Fe u p (Xi2 k im) := by
  unfold Pl1 Fe
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hu : (im * (1 - k)) ^ n = 1 := by rw [h2, one_pow]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_intCast, hψ]
  have e : (1 - k) ^ (p - 1) = (1 - k) ^ (p - 1 - n) * (1 - k) ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  unfold Xi2
  simp only [mul_pow, ← pow_mul] at hu ⊢
  linear_combination (-(((u n : ℤ) : R) * k ^ (2 * n) * (1 + k) ^ n * (1 - k) ^ (p - 1 - n))) * hu
lemma Pl2_hom {S : Type*} [CommRing S] (ψ : S[X] →+* R) (k ip : R) (hψ : ψ X = k)
    (h1 : ip * (1 + k) = 1) (u : ℕ → ℤ) (p : ℕ) :
    ψ (Pl2 S u p) = (1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip) := by
  unfold Pl2 Fe
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hu : (ip * (1 + k)) ^ (2 * n) = 1 := by rw [h1, one_pow]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_intCast, hψ]
  have e : (1 + k) ^ (2 * (p - 1)) = (1 + k) ^ (2 * (p - 1 - n)) * (1 + k) ^ (2 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  unfold Xi
  simp only [mul_pow, ← pow_mul] at hu ⊢
  linear_combination (-(((u n : ℤ) : R) * k ^ n * (1 - k) ^ (2 * n) * (1 + k) ^ (2 * (p - 1 - n)))) * hu
lemma Pl1_map {S : Type*} [CommRing S] (u : ℕ → ℤ) (p : ℕ) :
    (Pl1 ℤ u p).map (Int.castRingHom S) = Pl1 S u p := by
  unfold Pl1
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_intCast]
lemma Pl2_map {S : Type*} [CommRing S] (u : ℕ → ℤ) (p : ℕ) :
    (Pl2 ℤ u p).map (Int.castRingHom S) = Pl2 S u p := by
  unfold Pl2
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_intCast]
lemma deg_term {S : Type*} [CommRing S] (z : ℤ) (a b c : ℕ) :
    (((z : ℤ) : S[X]) * X ^ a * (1 + X) ^ b * (1 - X) ^ c).natDegree ≤ a + b + c := by
  have h1 : ((1 : S[X]) + X).natDegree ≤ 1 := by compute_degree
  have h2 : ((1 : S[X]) - X).natDegree ≤ 1 := by compute_degree
  have h0 : (((z : ℤ) : S[X])).natDegree ≤ 0 := (natDegree_intCast (R := S) z).le
  have e1 := natDegree_mul_le_of_le h0 (natDegree_X_pow_le (R := S) a)
  have e2 := natDegree_mul_le_of_le e1 (natDegree_pow_le_of_le b h1)
  have e3 := natDegree_mul_le_of_le e2 (natDegree_pow_le_of_le c h2)
  omega
lemma deg_term2 {S : Type*} [CommRing S] (z : ℤ) (a b c : ℕ) :
    (((z : ℤ) : S[X]) * X ^ a * (1 - X) ^ c * (1 + X) ^ b).natDegree ≤ a + b + c := by
  have h1 : ((1 : S[X]) + X).natDegree ≤ 1 := by compute_degree
  have h2 : ((1 : S[X]) - X).natDegree ≤ 1 := by compute_degree
  have h0 : (((z : ℤ) : S[X])).natDegree ≤ 0 := (natDegree_intCast (R := S) z).le
  have e1 := natDegree_mul_le_of_le h0 (natDegree_X_pow_le (R := S) a)
  have e2 := natDegree_mul_le_of_le e1 (natDegree_pow_le_of_le c h2)
  have e3 := natDegree_mul_le_of_le e2 (natDegree_pow_le_of_le b h1)
  omega
end Basics
section F4thm
lemma cc_ev (x : PowerSeries ℤ) (hx : PowerSeries.constantCoeff x = 0) (f : ℤ[X]) :
    PowerSeries.constantCoeff (ev x f) = f.coeff 0 := by
  unfold ev
  rw [coe_eval₂RingHom, hom_eval₂, hx, eval₂_at_zero]
  simp
lemma FF_coeff_zero (u : ℕ → ℤ) (m : ℕ) : (FF u (m + 1) : ℤ[X]).coeff 0 = u 0 := by
  unfold FF
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
theorem F4 (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (M : ℕ) :
    (PowerSeries.X : PowerSeries ℤ) ^ M ∣ ev (Xi PowerSeries.X ipP) (FF u M)
      - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u M) := by
  rcases M with _ | m
  · simp
  have hξ : PowerSeries.constantCoeff (Xi PowerSeries.X ipP) = 0 := by simp [Xi]
  have hξ2 : PowerSeries.constantCoeff (Xi2 PowerSeries.X imP) = 0 := by simp [Xi2]
  have hμ : PowerSeries.constantCoeff (Mu PowerSeries.X imP) = 1 := by
    simp [Mu, imP, PowerSeries.constantCoeff_invOfUnit]
  apply uniq
  · rw [map_sub, map_mul, cc_ev _ hξ, cc_ev _ hξ2, hμ, FF_coeff_zero]
    ring
  · have p1 := pull1 isDer_dP PowerSeries.X ipP imP dP_X ipP_mul imP_mul (FF u (m + 1))
    have p2 := pull2 isDer_dP PowerSeries.X ipP imP dP_X ipP_mul imP_mul (FF u (m + 1))
    have hdvd : (X : ℤ[X]) ^ (m + 1) ∣ Lp (FF u (m + 1) : ℤ[X]) := by
      rw [Lp_FF u hu0 hu1 hur m]
      exact dvd_neg.mpr ((dvd_mul_left _ _).mul_right _)
    obtain ⟨Q, hQ⟩ := hdvd
    have hX1 : (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) ∣ Xi PowerSeries.X ipP ^ (m + 1) :=
      pow_dvd_pow_of_dvd ⟨(1 - PowerSeries.X) ^ 2 * ipP ^ 2, by unfold Xi; ring⟩ (m + 1)
    have hX2 : (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) ∣ Xi2 PowerSeries.X imP ^ (m + 1) :=
      pow_dvd_pow_of_dvd ⟨PowerSeries.X * (1 + PowerSeries.X) * imP, by unfold Xi2; ring⟩ (m + 1)
    have e : A2 PowerSeries.X * dP (dP (ev (Xi PowerSeries.X ipP) (FF u (m + 1))
            - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u (m + 1))))
          + A1 PowerSeries.X * dP (ev (Xi PowerSeries.X ipP) (FF u (m + 1))
            - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u (m + 1)))
          + A0 PowerSeries.X * (ev (Xi PowerSeries.X ipP) (FF u (m + 1))
            - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u (m + 1)))
        = C1 PowerSeries.X imP * ev (Xi PowerSeries.X ipP) (Lp (FF u (m + 1)))
          - C2 PowerSeries.X * ev (Xi2 PowerSeries.X imP) (Lp (FF u (m + 1))) := by
      rw [← p1, ← p2, map_sub, map_sub]
      ring
    rw [e, hQ]
    simp only [map_mul, map_pow, ev_X]
    apply dvd_sub
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hX1 _) _
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hX2 _) _
end F4thm
section ModP
variable (p : ℕ)
noncomputable def Psi : PowerSeries ℤ →+* PowerSeries (ZMod p) :=
  PowerSeries.map (Int.castRingHom (ZMod p))
lemma Psi_X : Psi p PowerSeries.X = PowerSeries.X := by
  unfold Psi; exact PowerSeries.map_X _
lemma p_zero_K : ((p : ℕ) : PowerSeries (ZMod p)) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (PowerSeries (ZMod p))) p, ZMod.natCast_self, map_zero]
lemma cast_K (z : ℤ) (c : ZMod p) (h : ((z : ℤ) : ZMod p) = c) :
    ((z : ℤ) : PowerSeries (ZMod p)) = algebraMap (ZMod p) (PowerSeries (ZMod p)) c := by
  rw [← h, map_intCast]
theorem Pl_core (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (ip im : PowerSeries (ZMod p))
    (hip : ip * (1 + PowerSeries.X) = 1) (him : im * (1 - PowerSeries.X) = 1)
    (T1 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Fe u p (Xi PowerSeries.X ip)
          * (1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
        - Mu PowerSeries.X im * (Fe u p (Xi2 PowerSeries.X im)
          * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)))) :
    Pl1 (ZMod p) u p = Pl2 (ZMod p) u p := by
  have hpK := p_zero_K p
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hadd : (1 + PowerSeries.X : PowerSeries (ZMod p)) ^ p = 1 + PowerSeries.X ^ p := by
    rw [add_pow_p p hp hpK, one_pow]
  have hsub : (1 - PowerSeries.X : PowerSeries (ZMod p)) ^ p = 1 - PowerSeries.X ^ p := by
    rw [sub_pow_p p hp hp2 hpK, one_pow]
  have h1p : ip ^ p * (1 + PowerSeries.X ^ p) = 1 := by
    rw [← hadd, ← mul_pow, hip, one_pow]
  have h2p : im ^ p * (1 - PowerSeries.X ^ p) = 1 := by
    rw [← hsub, ← mul_pow, him, one_pow]
  have x1 : Xi (PowerSeries.X ^ p) (ip ^ p) = (Xi PowerSeries.X ip) ^ p := by
    unfold Xi; rw [← hsub]; simp only [mul_pow, ← pow_mul]; ring
  have x2 : Xi2 (PowerSeries.X ^ p) (im ^ p) = (Xi2 PowerSeries.X im) ^ p := by
    unfold Xi2; rw [← hadd]; simp only [mul_pow, ← pow_mul]; ring
  have x3 : Mu (PowerSeries.X ^ p) (im ^ p) = (Mu PowerSeries.X im) ^ p := by
    unfold Mu; rw [← hadd]; simp only [mul_pow, ← pow_mul]; ring
  have E3 := iso_E3 (PowerSeries.X ^ p) (ip ^ p) (im ^ p) h1p h2p
  rw [x1, x2, x3] at E3
  have T2 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ (1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
        - Mu PowerSeries.X im ^ p
          * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)) :=
    ⟨-(W3 (PowerSeries.X ^ p) * (ip ^ p) ^ 4 * (im ^ p) ^ 3), by linear_combination E3⟩
  have hpow : Mu PowerSeries.X im ^ p = Mu PowerSeries.X im * Mu PowerSeries.X im ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have T3 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Mu PowerSeries.X im * ((1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p))
          * (Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im))) := by
    have h := dvd_sub T1 (Dvd.dvd.mul_left T2 (Fe u p (Xi PowerSeries.X ip)))
    have e : Fe u p (Xi PowerSeries.X ip)
          * (1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
        - Mu PowerSeries.X im * (Fe u p (Xi2 PowerSeries.X im)
          * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)))
        - Fe u p (Xi PowerSeries.X ip)
          * ((1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
            - Mu PowerSeries.X im ^ p
              * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)))
        = Mu PowerSeries.X im * ((1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p))
          * (Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im))) := by
      rw [hpow]; ring
    rw [e] at h
    exact h
  have hμu : IsUnit (Mu PowerSeries.X im) :=
    IsUnit.of_mul_eq_one (ip ^ 2 * (1 - PowerSeries.X)) (by
      unfold Mu
      linear_combination (ip * (1 + PowerSeries.X)) ^ 2 * him + (ip * (1 + PowerSeries.X) + 1) * hip)
  have hΦu : IsUnit (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff (Xi2 PowerSeries.X im) = 0 := by simp [Xi2]
    have hp0 : p ≠ 0 := hp.ne_zero
    have h2p0 : 2 * p ≠ 0 := by omega
    simp [hc, hp0, h2p0]
  have T4 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im) :=
    (hΦu.dvd_mul_left).mp ((hμu.dvd_mul_left).mp T3)
  have T5 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ (1 + PowerSeries.X) ^ (2 * (p - 1)) * Fe u p (Xi PowerSeries.X ip)
        - (1 - PowerSeries.X) ^ (p - 1) * Fe u p (Xi2 PowerSeries.X im) := by
    have h := Dvd.dvd.mul_left T4 ((1 - PowerSeries.X) ^ (p - 1))
    have hu : (im * (1 - PowerSeries.X)) ^ (p - 1) = 1 := by rw [him, one_pow]
    have e : (1 - PowerSeries.X) ^ (p - 1)
          * (Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im))
        = (1 + PowerSeries.X) ^ (2 * (p - 1)) * Fe u p (Xi PowerSeries.X ip)
          - (1 - PowerSeries.X) ^ (p - 1) * Fe u p (Xi2 PowerSeries.X im) := by
      unfold Mu
      simp only [mul_pow, ← pow_mul] at hu ⊢
      linear_combination ((1 + PowerSeries.X) ^ (2 * (p - 1)) * Fe u p (Xi PowerSeries.X ip)) * hu
    rw [e] at h
    exact h
  have c2 := Pl2_hom (S := ZMod p) (Polynomial.coeToPowerSeries.ringHom) PowerSeries.X ip
    Polynomial.coe_X hip u p
  have c1 := Pl1_hom (S := ZMod p) (Polynomial.coeToPowerSeries.ringHom) PowerSeries.X im
    Polynomial.coe_X him u p
  rw [← c2, ← c1, ← map_sub] at T5
  have hcoef : ∀ m, (Pl2 (ZMod p) u p - Pl1 (ZMod p) u p).coeff m = 0 := by
    intro m
    by_cases hm : m < 3 * p
    · have h := PowerSeries.X_pow_dvd_iff.mp T5 m hm
      rwa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at h
    · apply coeff_eq_zero_of_natDegree_lt
      have d1 : (Pl1 (ZMod p) u p).natDegree ≤ 3 * p - 3 := by
        unfold Pl1
        apply natDegree_sum_le_of_forall_le
        intro n hn
        have hn' := Finset.mem_range.mp hn
        exact (deg_term _ _ _ _).trans (by omega)
      have d2 : (Pl2 (ZMod p) u p).natDegree ≤ 3 * p - 3 := by
        unfold Pl2
        apply natDegree_sum_le_of_forall_le
        intro n hn
        have hn' := Finset.mem_range.mp hn
        exact (deg_term2 _ _ _ _).trans (by omega)
      have d3 := (natDegree_sub_le (Pl2 (ZMod p) u p) (Pl1 (ZMod p) u p)).trans (max_le d2 d1)
      omega
  have hz : Pl2 (ZMod p) u p - Pl1 (ZMod p) u p = 0 :=
    Polynomial.ext (fun m => by rw [hcoef m, coeff_zero])
  exact (sub_eq_zero.mp hz).symm
theorem Pl_eq (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19) :
    Pl1 (ZMod p) u p = Pl2 (ZMod p) u p := by
  have hpK := p_zero_K p
  have hip : Psi p ipP * (1 + PowerSeries.X) = 1 := by
    have h := congrArg (Psi p) ipP_mul
    rwa [map_mul, map_add, map_one, Psi_X] at h
  have him : Psi p imP * (1 - PowerSeries.X) = 1 := by
    have h := congrArg (Psi p) imP_mul
    rwa [map_mul, map_sub, map_one, Psi_X] at h
  have T1 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Fe u (3 * p) (Xi PowerSeries.X (Psi p ipP))
        - Mu PowerSeries.X (Psi p imP) * Fe u (3 * p) (Xi2 PowerSeries.X (Psi p imP)) := by
    have h := map_dvd (Psi p) (F4 u hu0 hu1 hur (3 * p))
    rwa [map_pow, Psi_X, map_sub, map_mul, ev_hom, ev_hom, Xi_map, Xi2_map, Mu_map, Psi_X, ev_FF, ev_FF]
      at h
  have hup' : ((u p : ℤ) : PowerSeries (ZMod p)) = 3 := by
    rw [cast_K p _ _ hup, map_ofNat]
  have hu2p' : ((u (2 * p) : ℤ) : PowerSeries (ZMod p)) = 19 := by
    rw [cast_K p _ _ hu2p, map_ofNat]
  rw [Fe_three p hp hpK u hu0 hu1 hur hup' hu2p', Fe_three p hp hpK u hu0 hu1 hur hup' hu2p'] at T1
  exact Pl_core p hp hp2 u (Psi p ipP) (Psi p imP) hip him T1
end ModP
section Elem
variable {B : Type*} [CommRing B]
theorem iso_elem (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (k ip im : B) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    (1 - k) ^ (p - 1) * Fe u p (Xi2 k im) = (1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip) := by
  have hZ := Pl_eq p hp hp2 u hu0 hu1 hur hup hu2p
  have hB : Pl1 B u p = Pl2 B u p := by
    have hd : (Pl1 ℤ u p - Pl2 ℤ u p).map (Int.castRingHom B) = 0 := by
      ext m
      rw [coeff_map, coeff_zero]
      have hm : ((Pl1 ℤ u p - Pl2 ℤ u p).map (Int.castRingHom (ZMod p))).coeff m = 0 := by
        rw [Polynomial.map_sub, Pl1_map, Pl2_map, hZ, sub_self, coeff_zero]
      rw [coeff_map, eq_intCast, CharP.intCast_eq_zero_iff (ZMod p) p] at hm
      obtain ⟨c, hc⟩ := hm
      rw [eq_intCast, hc]
      push_cast
      rw [hpB, zero_mul]
    rw [Polynomial.map_sub, Pl1_map, Pl2_map] at hd
    exact sub_eq_zero.mp hd
  have e1 := Pl1_hom (S := B) (evalRingHom k) k im (by simp) h2 u p
  have e2 := Pl2_hom (S := B) (evalRingHom k) k ip (by simp) h1 u p
  rw [← e1, ← e2, hB]
end Elem
end OMA.H4
end
section
namespace OMA.H4
section Zyklus
variable {B : Type*} [CommRing B]
lemma unit_pow_cancel (a b c : B) (hab : a * b = 1) (n : ℕ) (h : a ^ n * c = 0) : c = 0 := by
  have h1 : (a * b) ^ n = 1 := by rw [hab, one_pow]
  have h2 : c = (a * b) ^ n * c := by rw [h1, one_mul]
  rw [h2, mul_pow]
  linear_combination (b ^ n) * h
lemma Fe_reflect (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (z z' : B) (hz : z * z' = -1) :
    z ^ (p - 1) * Fe u p z' = Fe u p z := by
  unfold Fe
  have hR : ∑ n ∈ Finset.range p, ((u n : ℤ) : B) * z ^ n
      = ∑ n ∈ Finset.range p, ((u (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n) :=
    (Finset.sum_range_reflect (fun n => ((u n : ℤ) : B) * z ^ n) p).symm
  rw [hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [u_reflect p hp hpB u hu0 hu1 hur n hn', hup1]
  have e : z ^ (p - 1) = z ^ (p - 1 - n) * z ^ n := by
    rw [← pow_add]; congr 1; omega
  have hzn : (z * z') ^ n = (-1) ^ n := by rw [hz]
  rw [e]
  linear_combination (((u n : ℤ) : B) * z ^ (p - 1 - n)) * hzn
theorem cyc (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (heul : ((-15 : ℤ) : B) ^ (p / 2) = -1)
    (k ip im k' ip' im' γ i2 : B) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1)
    (h1' : ip' * (1 + k') = 1) (h2' : im' * (1 - k') = 1)
    (h6 : Xi k' ip' = Xi2 k im) (h7 : Xi2 k' im' * Xi k ip = -1)
    (h8 : γ = (1 + k) ^ 2 * im * (1 + k') ^ 2 * im' * Xi k ip) (h9 : γ ^ 2 - γ + 4 = 0)
    (hi2 : 2 * i2 = 1) :
    Fe u p (Xi k ip) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp.one_lt.le
  have I1 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p k ip im h1 h2
  have I2 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p k' ip' im' h1' h2'
  rw [h6] at I2
  have Rf := Fe_reflect p hp hpB u hu0 hu1 hur hup1 (Xi k ip) (Xi2 k' im') (by rw [mul_comm]; exact h7)
  set x := Xi k ip with hx
  set Fx := Fe u p x with hFx
  set Fw := Fe u p (Xi2 k' im') with hFw
  set F1 := Fe u p (Xi2 k im) with hF1
  have hγ : γ * ((1 - k) * (1 - k')) = (1 + k) ^ 2 * (1 + k') ^ 2 * x := by
    rw [h8]
    linear_combination ((1 + k) ^ 2 * (1 + k') ^ 2 * x * (im' * (1 - k'))) * h2
      + ((1 + k) ^ 2 * (1 + k') ^ 2 * x) * h2'
  have hγp : γ ^ (p - 1) * ((1 - k) ^ (p - 1) * (1 - k') ^ (p - 1))
      = (1 + k) ^ (2 * (p - 1)) * (1 + k') ^ (2 * (p - 1)) * x ^ (p - 1) := by
    rw [← mul_pow, ← mul_pow, hγ]
    simp only [mul_pow, ← pow_mul]
  have key0 : ((1 - k) ^ (p - 1) * (1 - k') ^ (p - 1)) * ((1 - γ ^ (p - 1)) * Fx) = 0 := by
    linear_combination ((1 - k') ^ (p - 1) * (1 - k) ^ (p - 1)) * (-Rf)
      + ((1 - k) ^ (p - 1) * x ^ (p - 1)) * I2
      + (x ^ (p - 1) * (1 + k') ^ (2 * (p - 1))) * I1 - Fx * hγp
  have key : ((1 - k) * (1 - k')) ^ (p - 1) * ((1 - γ ^ (p - 1)) * Fx) = 0 := by
    rw [mul_pow]; exact key0
  have key2 : (1 - γ ^ (p - 1)) * Fx = 0 :=
    unit_pow_cancel ((1 - k) * (1 - k')) (im * im') _
      (by linear_combination (im' * (1 - k')) * h2 + h2') (p - 1) key
  have hδ2 : (2 * γ - 1) ^ 2 = ((-15 : ℤ) : B) := by
    push_cast
    linear_combination 4 * h9
  have hpodd : p = 2 * (p / 2) + 1 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hδp : (2 * γ - 1) ^ p = -(2 * γ - 1) := by
    conv_lhs => rw [hpodd]
    rw [pow_succ, pow_mul, hδ2, heul]
    ring
  have h2p : (2 : B) ^ p = 2 := by
    have h := add_pow_p p hp hpB (1 : B) 1
    rw [one_pow] at h
    have e2 : (1 : B) + 1 = 2 := by norm_num
    rw [e2] at h
    exact h
  have hδp2 : (2 * γ - 1) ^ p = 2 * γ ^ p - 1 := by
    rw [sub_pow_p p hp hp2 hpB, mul_pow, h2p, one_pow]
  have hγpow : γ ^ p = 1 - γ := by
    have h := hδp2.symm.trans hδp
    linear_combination i2 * h - (γ ^ p - 1 + γ) * hi2
  have hsplit : γ ^ p = γ * γ ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h15 : (1 - γ ^ (p - 1)) * (γ * (2 * γ - 1)) = ((-15 : ℤ) : B) := by
    rw [← hδ2]
    have h := hsplit.symm.trans hγpow
    linear_combination (-(2 * γ - 1)) * h
  have h15F : ((-15 : ℤ) : B) * Fx = 0 := by
    rw [← h15]
    linear_combination (γ * (2 * γ - 1)) * key2
  have hu3 := isUnit_natCast_of_lt (B := B) p hp hpB 3 (by norm_num) (by omega)
  have hu5 := isUnit_natCast_of_lt (B := B) p hp hpB 5 (by norm_num) (by omega)
  obtain ⟨v3, hv3⟩ := hu3.exists_right_inv
  obtain ⟨v5, hv5⟩ := hu5.exists_right_inv
  rw [Int.cast_neg, Int.cast_ofNat] at h15F
  rw [Nat.cast_ofNat] at hv3 hv5
  linear_combination (-(v3 * v5)) * h15F - (Fx * (5 * v5)) * hv3 - Fx * hv5
theorem y_chain (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1)
    (k ip im κ iκp iκm yi : B) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1)
    (h10 : iκp * (1 + κ) = 1) (h11 : iκm * (1 - κ) = 1)
    (h13 : Xi κ iκp * Xi2 k im = -1) (h14 : yi * Xi2 κ iκm = 1)
    (hx : Fe u p (Xi k ip) = 0) :
    Fe u p (Xi2 κ iκm) = 0 ∧ Fe u p (-yi) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have I1 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p k ip im h1 h2
  rw [hx, mul_zero] at I1
  have F1 : Fe u p (Xi2 k im) = 0 :=
    unit_pow_cancel (1 - k) im _ (by linear_combination h2) (p - 1) I1
  have R1 := Fe_reflect p hp hpB u hu0 hu1 hur hup1 (Xi2 k im) (Xi κ iκp)
    (by rw [mul_comm]; exact h13)
  rw [F1] at R1
  have F2 : Fe u p (Xi κ iκp) = 0 :=
    unit_pow_cancel (Xi2 k im) (-(Xi κ iκp)) _ (by linear_combination -h13) (p - 1) R1
  have I3 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p κ iκp iκm h10 h11
  rw [F2, mul_zero] at I3
  have F3 : Fe u p (Xi2 κ iκm) = 0 :=
    unit_pow_cancel (1 - κ) iκm _ (by linear_combination h11) (p - 1) I3
  have R2 := Fe_reflect p hp hpB u hu0 hu1 hur hup1 (Xi2 κ iκm) (-yi) (by linear_combination -h14)
  rw [F3] at R2
  have F4' : Fe u p (-yi) = 0 :=
    unit_pow_cancel (Xi2 κ iκm) yi _ (by linear_combination h14) (p - 1) R2
  exact ⟨F3, F4'⟩
end Zyklus
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def TT {B : Type*} [CommRing B] (p : ℕ) (u : ℕ → ℤ) : B[X] :=
  ∑ n ∈ Finset.range p, C ((thz p u n : ℤ) : B) * X ^ n
noncomputable def Te {B : Type*} [CommRing B] (p : ℕ) (u : ℕ → ℤ) (x : B) : B :=
  ∑ n ∈ Finset.range p, ((thz p u n : ℤ) : B) * x ^ n
def Fe1 {B : Type*} [CommRing B] (u : ℕ → ℤ) (M : ℕ) (x : B) : B :=
  ∑ n ∈ Finset.range M, (n : B) * ((u n : ℤ) : B) * x ^ n
noncomputable def Te1 {B : Type*} [CommRing B] (p : ℕ) (u : ℕ → ℤ) (x : B) : B :=
  ∑ n ∈ Finset.range p, (n : B) * ((thz p u n : ℤ) : B) * x ^ n
noncomputable def Lq {B : Type*} [CommRing B] (f : B[X]) : B[X] :=
  2 * (1 - 11 * X - X ^ 2) * (X * derivative f) - (11 * X + 2 * X ^ 2) * f
lemma aw_cast_zero {B : Type*} [CommRing B] (p : ℕ) (hpB : ((p : ℕ) : B) = 0) (a : ℤ)
    (h : (p : ℤ) ∣ a) : ((a : ℤ) : B) = 0 := by
  obtain ⟨c, rfl⟩ := h
  push_cast
  rw [hpB, zero_mul]
lemma aw_cast_one {B : Type*} [CommRing B] (p : ℕ) (hpp : ((p : ℕ) : B) ^ 2 = 0) (a : ℤ)
    (h : ((a : ℤ) : ZMod (p ^ 2)) = 1) : ((a : ℤ) : B) = 1 := by
  have h0 : ((a - 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨c, hc⟩ := h0
  have hc' := congrArg (Int.cast : ℤ → B) hc
  push_cast at hc'
  linear_combination hc' + (c : B) * hpp
lemma aw_coeff_sumC {S : Type*} [CommRing S] (a : ℕ → S) (M n : ℕ) :
    (∑ k ∈ Finset.range M, C (a k) * X ^ k : S[X]).coeff n = if n < M then a n else 0 := by
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hn
      exact absurd (Finset.mem_range.2 h) hn
  · apply Finset.sum_eq_zero
    intro b hb
    have hnb : n ≠ b := by
      intro e
      subst e
      exact h (Finset.mem_range.1 hb)
    simp [coeff_C_mul, coeff_X_pow, hnb]
lemma aw_natDegree_sumC {S : Type*} [CommRing S] (a : ℕ → S) (M : ℕ) :
    (∑ k ∈ Finset.range M, C (a k) * X ^ k : S[X]).natDegree ≤ M - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := Finset.mem_range.1 hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
lemma aw_theta_sumC {S : Type*} [CommRing S] (a : ℕ → S) (M : ℕ) :
    X * derivative (∑ k ∈ Finset.range M, C (a k) * X ^ k : S[X])
      = ∑ k ∈ Finset.range M, C ((k : S) * a k) * X ^ k := by
  ext n
  rw [coeff_theta, aw_coeff_sumC, aw_coeff_sumC]
  split_ifs <;> ring
lemma aw_ev_sumC {S B : Type*} [CommRing S] [CommRing B] (φ : S →+* B) (x : B) (a : ℕ → S)
    (M : ℕ) :
    eval₂ φ x (∑ k ∈ Finset.range M, C (a k) * X ^ k : S[X])
      = ∑ k ∈ Finset.range M, φ (a k) * x ^ k := by
  rw [eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
lemma aw_coeff_TT {B : Type*} [CommRing B] (p : ℕ) (u : ℕ → ℤ) (n : ℕ) :
    (TT p u : B[X]).coeff n = if n < p then ((thz p u n : ℤ) : B) else 0 := by
  unfold TT
  exact aw_coeff_sumC (fun k => ((thz p u k : ℤ) : B)) p n
lemma aw_theta_FF {S : Type*} [CommRing S] (u : ℕ → ℤ) (M : ℕ) :
    X * derivative (FF u M : S[X]) = ∑ k ∈ Finset.range M, C ((k : S) * ((u k : ℤ) : S)) * X ^ k := by
  unfold FF
  exact aw_theta_sumC (fun k => ((u k : ℤ) : S)) M
lemma aw_theta_TT {S : Type*} [CommRing S] (p : ℕ) (u : ℕ → ℤ) :
    X * derivative (TT p u : S[X])
      = ∑ k ∈ Finset.range p, C ((k : S) * ((thz p u k : ℤ) : S)) * X ^ k := by
  unfold TT
  exact aw_theta_sumC (fun k => ((thz p u k : ℤ) : S)) p
lemma aw_Lq_eq {B : Type*} [CommRing B] (f : B[X]) :
    Lq f = C 2 * (X * derivative f) - X * (C 22 * (X * derivative f) + C 11 * f)
      - X ^ 2 * (C 2 * (X * derivative f) + C 2 * f) := by
  rw [C_ofNat, C_ofNat, C_ofNat]
  unfold Lq
  ring
lemma aw_coeff_Lq_zero {B : Type*} [CommRing B] (f : B[X]) : (Lq f).coeff 0 = 0 := by
  rw [aw_Lq_eq, coeff_sub, coeff_sub, coeff_X_mul_zero, coeff_X_pow_mul', coeff_C_mul, coeff_theta]
  simp
lemma aw_coeff_Lq_one {B : Type*} [CommRing B] (f : B[X]) :
    (Lq f).coeff 1 = 2 * f.coeff 1 - 11 * f.coeff 0 := by
  rw [aw_Lq_eq, coeff_sub, coeff_sub, coeff_C_mul, coeff_theta, coeff_X_mul_one, coeff_X_pow_mul',
    if_neg (by norm_num : ¬ (2 ≤ 1))]
  simp only [coeff_add, coeff_C_mul, coeff_theta]
  push_cast
  ring
lemma aw_coeff_Lq_add_two {B : Type*} [CommRing B] (f : B[X]) (n : ℕ) :
    (Lq f).coeff (n + 2) = 2 * ((n : B) + 2) * f.coeff (n + 2)
      - (22 * (n : B) + 33) * f.coeff (n + 1) - 2 * ((n : B) + 1) * f.coeff n := by
  rw [aw_Lq_eq, coeff_sub, coeff_sub, coeff_C_mul, coeff_theta, coeff_X_pow_mul,
    show n + 2 = (n + 1) + 1 from rfl, coeff_X_mul]
  simp only [coeff_add, coeff_C_mul, coeff_theta]
  push_cast
  ring
lemma aw_wr_identity {S : Type*} [CommRing S] (F T : S[X]) :
    X * derivative ((1 - 11 * X - X ^ 2) * (F * (X * derivative T) - T * (X * derivative F) + F ^ 2))
      = F * Lp T - T * Lp F + F * Lq F := by
  unfold Lp Lq
  simp only [pow_two, derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_one,
    derivative_ofNat]
  ring
lemma eval_TT {B : Type*} [CommRing B] (p : ℕ) (u : ℕ → ℤ) (x : B) :
    eval x (TT p u : B[X]) = Te p u x := by
  unfold TT Te
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul, eval_pow, eval_X, eval_C]
theorem Lp_TT {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpB : ((p : ℕ) : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    Lp (TT p u : B[X]) = -Lq (FF u p : B[X]) := by
  have hpp : ((p : ℕ) : B) ^ 2 = 0 := by rw [hpB]; ring
  have hup1 : ((u (p - 1) : ℤ) : B) = 1 := aw_cast_one p hpp _ hup1z
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  ext i
  rw [coeff_neg]
  match i with
  | 0 => rw [coeff_Lp_zero, aw_coeff_Lq_zero, neg_zero]
  | 1 =>
    rw [coeff_Lp_one, aw_coeff_Lq_one]
    simp only [aw_coeff_TT, coeff_FF, if_pos (show 1 < p by omega), if_pos (show 0 < p by omega)]
    rw [thz_one, thz_zero, hu0, hu1]
    push_cast
    ring
  | m + 2 =>
    rw [coeff_Lp_add_two, aw_coeff_Lq_add_two]
    simp only [aw_coeff_TT, coeff_FF]
    rcases lt_or_ge (m + 2) p with h1 | h1
    · simp only [if_pos h1, if_pos (show m + 1 < p by omega), if_pos (show m < p by omega)]
      have h := aw_cast_zero p hpB _ (thz_rel p hp u m h1)
      push_cast at h
      linear_combination h
    rcases eq_or_lt_of_le h1 with h2 | h2
    · simp only [if_neg (show ¬ (m + 2 < p) by omega), if_pos (show m + 1 < p by omega),
        if_pos (show m < p by omega)]
      have e1 : p - 1 = m + 1 := by omega
      have e2 : p - 1 - 1 = m := by omega
      have hmB : (m : B) = -2 := by
        have e : ((m + 2 : ℕ) : B) = 0 := by rw [← h2]; exact hpB
        push_cast at e
        linear_combination e
      have hθ1 := aw_cast_zero p hpB _ (thz_pred p hp hp2 u hu0 hu1 hur hup1z)
      rw [e1] at hθ1
      have hθ0' := thz_reflect p hp hp2 u hu0 hu1 hur hup1z 1 (by omega)
      rw [e2, thz_one] at hθ0'
      have hθ0 := aw_cast_zero p hpB _ hθ0'
      push_cast at hθ0
      have hu' := u_reflect (B := B) p hp hpB u hu0 hu1 hur 1 (by omega)
      rw [e2, e1, hu1] at hu'
      push_cast at hu'
      rw [e1] at hup1
      rw [hmB]
      linear_combination (-3 : B) * hθ1 + hθ0 + 2 * hu' + 5 * hup1
    · simp only [if_neg (show ¬ (m + 2 < p) by omega), if_neg (show ¬ (m + 1 < p) by omega)]
      rcases eq_or_lt_of_le (show p + 1 ≤ m + 2 by omega) with h3 | h3
      · simp only [if_pos (show m < p by omega)]
        have hm1 : (m : B) + 1 = 0 := by
          have e : ((m + 1 : ℕ) : B) = 0 := by rw [show m + 1 = p by omega]; exact hpB
          push_cast at e
          exact e
        linear_combination (-((m : B) + 1) * ((thz p u m : ℤ) : B) - 2 * ((u m : ℤ) : B)) * hm1
      · simp only [if_neg (show ¬ (m < p) by omega)]
        ring
lemma aw_wr_core (p : ℕ) [hpf : Fact p.Prime] (F T : (ZMod p)[X])
    (hLT : Lp T = -Lq F) (hLF : Lp F = 0)
    (hdF : F.natDegree ≤ p - 1) (hdT : T.natDegree ≤ p - 1)
    (hF0 : F.coeff 0 = 1) (hFt : F.coeff (p - 1) = 1) :
    F * (X * derivative T) - T * (X * derivative F) + F ^ 2 = (1 - 11 * X - X ^ 2) ^ (p - 1) := by
  have hp : p.Prime := hpf.out
  have hp2 := hp.two_le
  have hpK : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  obtain ⟨A, hA⟩ : ∃ A : (ZMod p)[X], A = 1 - 11 * X - X ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (ZMod p)[X], H = F * (X * derivative T) - T * (X * derivative F) + F ^ 2 :=
    ⟨_, rfl⟩
  rw [← hH, ← hA]
  have hθ : X * derivative (A * H) = 0 := by
    rw [hA, hH, aw_wr_identity, hLT, hLF]
    ring
  have hd : derivative (A * H) = 0 := (mul_eq_zero.mp hθ).resolve_left X_ne_zero
  have hdA : A.natDegree ≤ 2 := by
    rw [hA]
    compute_degree
  have hA2 : A.coeff 2 = -1 := by
    rw [hA]
    simp [coeff_X, coeff_one]
  have h2A : 2 ≤ A.natDegree :=
    le_natDegree_of_ne_zero (by rw [hA2]; exact neg_ne_zero.mpr one_ne_zero)
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h2A
    omega
  have hdθT : (X * derivative T).natDegree ≤ p - 1 :=
    natDegree_mul_le.trans (by
      have := natDegree_X_le (R := ZMod p)
      have := natDegree_derivative_le T
      omega)
  have hdθF : (X * derivative F).natDegree ≤ p - 1 :=
    natDegree_mul_le.trans (by
      have := natDegree_X_le (R := ZMod p)
      have := natDegree_derivative_le F
      omega)
  have hdH : H.natDegree ≤ p - 1 + (p - 1) := by
    rw [hH]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
    · rw [pow_two]
      exact natDegree_mul_le.trans (by omega)
  have hdG : (A * H).natDegree ≤ 2 * p := natDegree_mul_le.trans (by omega)
  have hdAp : (A ^ p).natDegree ≤ 2 * p := (natDegree_pow_le_of_le p hdA).trans (by omega)
  obtain ⟨D, hD⟩ : ∃ D : (ZMod p)[X], D = A * H - A ^ p := ⟨_, rfl⟩
  have hdD : D.natDegree ≤ 2 * p := by
    rw [hD]
    exact (natDegree_sub_le _ _).trans (max_le hdG hdAp)
  have hderD : derivative D = 0 := by
    rw [hD, derivative_sub, hd, derivative_pow, hpK, map_zero]
    ring
  have hH0 : H.coeff 0 = 1 := by
    rw [hH, coeff_add, coeff_sub, mul_coeff_zero F, mul_coeff_zero T, pow_two, mul_coeff_zero F F,
      coeff_X_mul_zero, coeff_X_mul_zero, hF0]
    ring
  have hD0 : D.coeff 0 = 0 := by
    rw [hD, coeff_sub, mul_coeff_zero, coeff_zero_eq_eval_zero (A ^ p), eval_pow,
      ← coeff_zero_eq_eval_zero, ZMod.pow_card, hH0]
    ring
  have hHt : H.coeff (p - 1 + (p - 1)) = 1 := by
    rw [hH, coeff_add, coeff_sub, coeff_mul_add_eq_of_natDegree_le hdF hdθT,
      coeff_mul_add_eq_of_natDegree_le hdT hdθF, pow_two, coeff_mul_add_eq_of_natDegree_le hdF hdF,
      coeff_theta, coeff_theta, hFt]
    ring
  have hD2p : D.coeff (2 * p) = 0 := by
    have hG2 : (A * H).coeff (2 * p) = A.coeff 2 * H.coeff (p - 1 + (p - 1)) := by
      rw [show 2 * p = 2 + (p - 1 + (p - 1)) by omega]
      exact coeff_mul_add_eq_of_natDegree_le hdA hdH
    have hAp2 : (A ^ p).coeff (2 * p) = A.coeff 2 ^ p := by
      rw [show 2 * p = p * 2 by ring]
      exact coeff_pow_of_natDegree_le hdA
    rw [hD, coeff_sub, hG2, hAp2, hHt, ZMod.pow_card]
    ring
  have hDform : D = C (D.coeff p) * X ^ p := by
    ext n
    rw [coeff_C_mul_X_pow]
    split_ifs with hnp
    · rw [hnp]
    · rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · rw [hn0, hD0]
      rcases lt_or_ge n (2 * p) with hn2 | hn2
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hc := coeff_derivative D m
        rw [hderD, coeff_zero] at hc
        have hne : ((m : ZMod p) + 1) ≠ 0 := by
          rw [← Nat.cast_succ]
          intro h
          rw [ZMod.natCast_eq_zero_iff] at h
          obtain ⟨k, hk⟩ := h
          rcases k with _ | _ | k
          · omega
          · omega
          · have : p * 2 ≤ p * (k + 1 + 1) := Nat.mul_le_mul_left p (by omega)
            omega
        exact (mul_eq_zero.mp hc.symm).resolve_right hne
      · rcases eq_or_lt_of_le hn2 with h | h
        · rw [← h, hD2p]
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hAp : A ^ p = A * A ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hDA : D = A * (H - A ^ (p - 1)) := by
    rw [hD, hAp]
    ring
  have hdvd : A ∣ C (D.coeff p) * X ^ p := ⟨H - A ^ (p - 1), hDform.symm.trans hDA⟩
  have hcop : IsCoprime A (X ^ p) :=
    (show IsCoprime A X from ⟨1, 11 + X, by rw [hA]; ring⟩).pow_right
  have hdvd2 : A ∣ C (D.coeff p) := hcop.dvd_of_dvd_mul_right hdvd
  have hdp : D.coeff p = 0 := by
    by_contra hne
    have hu : IsUnit (C (D.coeff p)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit hdvd2 hu)
    omega
  have hD00 : D = 0 := by
    rw [hDform, hdp, map_zero, zero_mul]
  have hfin : A * (H - A ^ (p - 1)) = 0 := by
    rw [← hDA]
    exact hD00
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left hA0)
theorem wronski (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    (FF u p : (ZMod p)[X]) * (X * derivative (TT p u : (ZMod p)[X]))
        - (TT p u : (ZMod p)[X]) * (X * derivative (FF u p : (ZMod p)[X])) + (FF u p : (ZMod p)[X]) ^ 2
      = (1 - 11 * X - X ^ 2) ^ (p - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpK : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hpX : ((p : ℕ) : (ZMod p)[X]) = 0 := by rw [← map_natCast C p, hpK, map_zero]
  have hpp : ((p : ℕ) : ZMod p) ^ 2 = 0 := by rw [hpK]; ring
  have hup1 : ((u (p - 1) : ℤ) : ZMod p) = 1 := aw_cast_one p hpp _ hup1z
  have hLT : Lp (TT p u : (ZMod p)[X]) = -Lq (FF u p : (ZMod p)[X]) :=
    Lp_TT p hp hp2 hpK u hu0 hu1 hur hup1z
  have hLF : Lp (FF u p : (ZMod p)[X]) = 0 := by
    have e : p - 1 + 1 = p := by omega
    have h0 : ((p - 1 : ℕ) : (ZMod p)[X]) + 1 = 0 := by
      have h1 : ((p - 1 + 1 : ℕ) : (ZMod p)[X]) = 0 := by rw [e]; exact hpX
      rw [Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have h := Lp_FF (B := ZMod p) u hu0 hu1 hur (p - 1)
    rw [h0, e] at h
    rw [h]
    ring
  have hdF : (FF u p : (ZMod p)[X]).natDegree ≤ p - 1 := by
    unfold FF
    exact aw_natDegree_sumC _ _
  have hdT : (TT p u : (ZMod p)[X]).natDegree ≤ p - 1 := by
    unfold TT
    exact aw_natDegree_sumC _ _
  have hF0 : (FF u p : (ZMod p)[X]).coeff 0 = 1 := by
    rw [coeff_FF, if_pos hp.pos, hu0, Int.cast_one]
  have hFt : (FF u p : (ZMod p)[X]).coeff (p - 1) = 1 := by
    rw [coeff_FF, if_pos (by omega), hup1]
  exact aw_wr_core p _ _ hLT hLF hdF hdT hF0 hFt
theorem wronski_elem {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpB : ((p : ℕ) : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (x : B) :
    Fe u p x * Te1 p u x - Te p u x * Fe1 u p x + Fe u p x ^ 2 = (1 - 11 * x - x ^ 2) ^ (p - 1) := by
  have hW := wronski p hp hp5 u hu0 hu1 hur hup1z
  have hI : ∀ a : ℤ, a ∈ Ideal.span {((p : ℕ) : ℤ)} → (Int.castRingHom B) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [hpB]
  let φ : ZMod p →+* B :=
    (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom B) hI).comp
      (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let ψ : (ZMod p)[X] →+* B := eval₂RingHom φ x
  have hX : ψ X = x := by simp [ψ]
  have hmap : ∀ P Q R S E : (ZMod p)[X], P * Q - R * S + P ^ 2 = E ^ (p - 1) →
      ψ P * ψ Q - ψ R * ψ S + ψ P ^ 2 = ψ E ^ (p - 1) := by
    intro P Q R S E h
    have := congrArg ψ h
    simpa only [map_add, map_sub, map_mul, map_pow] using this
  have h := hmap _ _ _ _ _ hW
  have eF : ψ (FF u p) = Fe u p x := by
    show eval₂ φ x (FF u p) = Fe u p x
    unfold FF Fe
    rw [aw_ev_sumC]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_intCast]
  have eT : ψ (TT p u) = Te p u x := by
    show eval₂ φ x (TT p u) = Te p u x
    unfold TT Te
    rw [aw_ev_sumC]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_intCast]
  have eF1 : ψ (X * derivative (FF u p)) = Fe1 u p x := by
    show eval₂ φ x (X * derivative (FF u p)) = Fe1 u p x
    rw [aw_theta_FF, aw_ev_sumC]
    unfold Fe1
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, map_natCast, map_intCast]
  have eT1 : ψ (X * derivative (TT p u)) = Te1 p u x := by
    show eval₂ φ x (X * derivative (TT p u)) = Te1 p u x
    rw [aw_theta_TT, aw_ev_sumC]
    unfold Te1
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, map_natCast, map_intCast]
  have eA : ψ (1 - 11 * X - X ^ 2) = 1 - 11 * x - x ^ 2 := by
    rw [map_sub, map_sub, map_one, map_mul, map_pow, hX, map_ofNat]
  rw [eF, eT, eF1, eT1, eA] at h
  exact h
theorem Te_reflect {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpB : ((p : ℕ) : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (z z' : B) (hz : z * z' = -1) :
    z ^ (p - 1) * Te p u z' = -Te p u z := by
  unfold Te
  have hR : ∑ n ∈ Finset.range p, ((thz p u n : ℤ) : B) * z ^ n
      = ∑ n ∈ Finset.range p, ((thz p u (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n) :=
    (Finset.sum_range_reflect (fun n => ((thz p u n : ℤ) : B) * z ^ n) p).symm
  rw [hR, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have h0 := aw_cast_zero p hpB _ (thz_reflect p hp hp2 u hu0 hu1 hur hup1z n hn')
  push_cast at h0
  have hsq : ((-1 : B) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e : z ^ (p - 1) = z ^ (p - 1 - n) * z ^ n := by
    rw [← pow_add]; congr 1; omega
  have hzn : (z * z') ^ n = (-1) ^ n := by rw [hz]
  rw [e]
  linear_combination (((thz p u n : ℤ) : B) * z ^ (p - 1 - n)) * hzn
    + (z ^ (p - 1 - n) * (-1 : B) ^ n) * h0
    - (((thz p u (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n)) * hsq
theorem Fe_reflect_sq {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (z z' : B) (hz : z * z' = -1) :
    z ^ (p - 1) * Fe u p z' = Fe u p z - ((p : ℕ) : B) * Te p u z := by
  have hup1 : ((u (p - 1) : ℤ) : B) = 1 := aw_cast_one p hpp _ hup1z
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hev : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  unfold Fe Te
  have hR : ∑ n ∈ Finset.range p, (((u n : ℤ) : B) * z ^ n
        - ((p : ℕ) : B) * (((thz p u n : ℤ) : B) * z ^ n))
      = ∑ n ∈ Finset.range p, (((u (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n)
        - ((p : ℕ) : B) * (((thz p u (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n))) :=
    (Finset.sum_range_reflect (fun n => ((u n : ℤ) : B) * z ^ n
        - ((p : ℕ) : B) * (((thz p u n : ℤ) : B) * z ^ n)) p).symm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hR]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hrs := u_reflect_sq (B := B) p hp hpp u hu0 hu1 hur hup1 (p - 1 - n) (by omega)
  rw [show p - 1 - (p - 1 - n) = n by omega] at hrs
  have hsign : (-1 : B) ^ (p - 1 - n) * (-1) ^ n = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : n ≤ p - 1)]
    exact hev.neg_one_pow
  have hsq : ((-1 : B) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e : z ^ (p - 1) = z ^ (p - 1 - n) * z ^ n := by
    rw [← pow_add]; congr 1; omega
  have hzn : (z * z') ^ n = (-1) ^ n := by rw [hz]
  rw [e]
  linear_combination z ^ (p - 1 - n) * hrs + (((u n : ℤ) : B) * z ^ (p - 1 - n)) * hzn
    - (((u n : ℤ) : B) * z ^ (p - 1 - n) * (-1 : B) ^ n) * hsign
    + (((u n : ℤ) : B) * z ^ (p - 1 - n) * (-1 : B) ^ (p - 1 - n)) * hsq
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def Ql1 (S : Type*) [CommRing S] (p : ℕ) (u : ℕ → ℤ) : S[X] :=
  ∑ n ∈ Finset.range p, ((thz p u n : ℤ) : S[X]) * X ^ (2 * n) * (1 + X) ^ n * (1 - X) ^ (p - 1 - n)
noncomputable def Ql2 (S : Type*) [CommRing S] (p : ℕ) (u : ℕ → ℤ) : S[X] :=
  ∑ n ∈ Finset.range p, ((thz p u n : ℤ) : S[X]) * X ^ n * (1 - X) ^ (2 * n) * (1 + X) ^ (2 * (p - 1 - n))
noncomputable def elL (S : Type*) [CommRing S] : S[X] := 1 - 4 * X - X ^ 2
noncomputable def elM (S : Type*) [CommRing S] : S[X] := 1 + X - X ^ 2
noncomputable def PsZ (p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.Ico 1 p, C (((p.choose j / p : ℕ) : ℤ)) * X ^ j
theorem PsZ_spec (p : ℕ) (hp : p.Prime) :
    C ((p : ℕ) : ℤ) * PsZ p = (1 + X) ^ p - 1 - X ^ p := by
  have hp0 := hp.pos
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold PsZ
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_comm (1 : ℤ[X]) X, add_pow,
    Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
  have hs : ∑ k ∈ Finset.range q, C ((q + 1 : ℕ) : ℤ)
        * (C (((q + 1).choose (1 + k) / (q + 1) : ℕ) : ℤ) * X ^ (1 + k))
      = ∑ k ∈ Finset.range q, X ^ (k + 1) * (((q + 1).choose (k + 1) : ℕ) : ℤ[X]) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [add_comm 1 k]
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega : k + 1 ≠ 0) (by omega : k + 1 < q + 1)
    rw [hc, Nat.mul_div_cancel_left c (by omega : 0 < q + 1), C_eq_natCast, C_eq_natCast]
    push_cast
    ring
  simp only [one_pow, mul_one, pow_zero, one_mul, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one]
  linear_combination hs
lemma av_der_pow_succ {S : Type*} [CommRing S] (f : S[X]) (k : ℕ) :
    derivative (f ^ (k + 1)) = ((k + 1 : ℕ) : S[X]) * f ^ k * derivative f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show f ^ (k + 1 + 1) = f ^ (k + 1) * f from pow_succ _ _, derivative_mul, ih]
    push_cast
    ring
lemma av_pow_der {S : Type*} [CommRing S] (f : S[X]) (k : ℕ) :
    f * derivative (f ^ k) = (k : S[X]) * f ^ k * derivative f := by
  cases k with
  | zero => simp
  | succ k =>
    rw [av_der_pow_succ]
    ring
theorem PsZ_der (p : ℕ) (hp : p.Prime) :
    derivative (PsZ p) = (1 + X) ^ (p - 1) - X ^ (p - 1) := by
  have h := congrArg (fun f => derivative f) (PsZ_spec p hp)
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_one,
    sub_zero] at h
  have h1 := av_der_pow_succ (1 + X : ℤ[X]) (p - 1)
  have h2 := av_der_pow_succ (X : ℤ[X]) (p - 1)
  rw [Nat.sub_add_cancel hp.one_le] at h1 h2
  rw [h1, h2] at h
  simp only [derivative_add, derivative_one, derivative_X, zero_add, mul_one] at h
  have hC : (C ((p : ℕ) : ℤ) : ℤ[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ hC
  rw [C_eq_natCast] at h ⊢
  linear_combination h
noncomputable def Psp (p : ℕ) : (ZMod p)[X] := (PsZ p).map (Int.castRingHom (ZMod p))
noncomputable def Psm (p : ℕ) : (ZMod p)[X] := (Psp p).comp (-X)
theorem Psp_der (p : ℕ) (hp : p.Prime) :
    derivative (Psp p) = (1 + X) ^ (p - 1) - X ^ (p - 1) := by
  unfold Psp
  rw [derivative_map, PsZ_der p hp]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X]
theorem Psm_der (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    derivative (Psm p) = -(1 - X) ^ (p - 1) + X ^ (p - 1) := by
  have hev : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  unfold Psm
  rw [derivative_comp, Psp_der p hp]
  simp only [sub_comp, add_comp, pow_comp, one_comp, X_comp, derivative_neg, derivative_X]
  rw [hev.neg_pow, ← sub_eq_add_neg]
  ring
lemma av_der_pow_p (p : ℕ) [hf : Fact p.Prime] (q : (ZMod p)[X]) : derivative (q ^ p) = 0 := by
  have hp : p.Prime := hf.out
  have h := av_der_pow_succ q (p - 1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  rw [h, show ((p : ℕ) : (ZMod p)[X]) = 0 by rw [← map_natCast C p, ZMod.natCast_self, map_zero],
    zero_mul, zero_mul]
lemma av_frob_a (p : ℕ) [Fact p.Prime] : (1 - X : (ZMod p)[X]) ^ p = 1 - X ^ p := by
  rw [← ZMod.expand_card (1 - X : (ZMod p)[X])]
  simp only [map_sub, map_one, expand_X]
lemma av_frob_b (p : ℕ) [Fact p.Prime] : (1 + X : (ZMod p)[X]) ^ p = 1 + X ^ p := by
  rw [← ZMod.expand_card (1 + X : (ZMod p)[X])]
  simp only [map_add, map_one, expand_X]
lemma av_frob_L (p : ℕ) [Fact p.Prime] :
    elL (ZMod p) ^ p = 1 - 4 * X ^ p - (X ^ p) ^ 2 := by
  rw [← ZMod.expand_card (elL (ZMod p))]
  unfold elL
  simp only [map_sub, map_one, map_mul, map_pow, map_ofNat, expand_X]
lemma av_frob_M (p : ℕ) [Fact p.Prime] :
    elM (ZMod p) ^ p = 1 + X ^ p - (X ^ p) ^ 2 := by
  rw [← ZMod.expand_card (elM (ZMod p))]
  unfold elM
  simp only [map_sub, map_add, map_one, map_pow, expand_X]
lemma av_hc {R : Type*} [CommRing R] (M L : R) (q : ℕ) :
    M ^ (q + 1) * L * (M * L ^ 2) ^ q = L ^ (q + 1) * M * (M ^ 2 * L) ^ q := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  ring
noncomputable def av_S2 (S : Type*) [CommRing S] (c : ℕ → S[X]) (p : ℕ) : S[X] :=
  ∑ n ∈ Finset.range p, c n * X ^ n * (1 - X) ^ (2 * n) * (1 + X) ^ (2 * (p - 1 - n))
noncomputable def av_S1 (S : Type*) [CommRing S] (c : ℕ → S[X]) (p : ℕ) : S[X] :=
  ∑ n ∈ Finset.range p, c n * X ^ (2 * n) * (1 + X) ^ n * (1 - X) ^ (p - 1 - n)
lemma av_S2_der {S : Type*} [CommRing S] (p : ℕ) (hp : ((p : ℕ) : S[X]) = 0) (c : ℕ → S[X])
    (hc : ∀ n, derivative (c n) = 0) :
    X * (1 - X) * (1 + X) * derivative (av_S2 S c p)
      = elL S * av_S2 S (fun n => (n : S[X]) * c n) p - 2 * X * (1 - X) * av_S2 S c p := by
  unfold av_S2
  try beta_reduce
  rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hA := av_pow_der (X : S[X]) n
  have hB := av_pow_der (1 - X : S[X]) (2 * n)
  have hC := av_pow_der (1 + X : S[X]) (2 * (p - 1 - n))
  have hm : ((p - 1 - n : ℕ) : S[X]) = -1 - n := by
    have e : p - 1 - n + n + 1 = p := by omega
    have e2 := congrArg (Nat.cast : ℕ → S[X]) e
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at e2
    linear_combination e2 + hp
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hB hC
  rw [hm] at hC
  simp only [derivative_X, derivative_sub, derivative_add, derivative_one] at hA hB hC
  simp only [derivative_mul, hc n, zero_mul, zero_add]
  unfold elL
  linear_combination ((1 - X) * (1 + X) * (1 - X) ^ (2 * n) * (1 + X) ^ (2 * (p - 1 - n)) * c n) * hA
    + (X * (1 + X) * c n * X ^ n * (1 + X) ^ (2 * (p - 1 - n))) * hB
    + (X * (1 - X) * c n * X ^ n * (1 - X) ^ (2 * n)) * hC
lemma av_S1_der {S : Type*} [CommRing S] (p : ℕ) (hp : ((p : ℕ) : S[X]) = 0) (c : ℕ → S[X])
    (hc : ∀ n, derivative (c n) = 0) :
    X * (1 - X) * (1 + X) * derivative (av_S1 S c p)
      = 2 * elM S * av_S1 S (fun n => (n : S[X]) * c n) p + X * (1 + X) * av_S1 S c p := by
  unfold av_S1
  try beta_reduce
  rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hA := av_pow_der (X : S[X]) (2 * n)
  have hB := av_pow_der (1 + X : S[X]) n
  have hC := av_pow_der (1 - X : S[X]) (p - 1 - n)
  have hm : ((p - 1 - n : ℕ) : S[X]) = -1 - n := by
    have e : p - 1 - n + n + 1 = p := by omega
    have e2 := congrArg (Nat.cast : ℕ → S[X]) e
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at e2
    linear_combination e2 + hp
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hA
  rw [hm] at hC
  simp only [derivative_X, derivative_sub, derivative_add, derivative_one] at hA hB hC
  simp only [derivative_mul, hc n, zero_mul, zero_add]
  unfold elM
  linear_combination ((1 - X) * (1 + X) * (1 + X) ^ n * (1 - X) ^ (p - 1 - n) * c n) * hA
    + (X * (1 - X) * c n * X ^ (2 * n) * (1 - X) ^ (p - 1 - n)) * hB
    + (X * (1 + X) * c n * X ^ (2 * n) * (1 + X) ^ n) * hC
lemma av_S2_hom {S R : Type*} [CommRing S] [CommRing R] (ψ : S[X] →+* R) (k ip : R) (hψ : ψ X = k)
    (h1 : ip * (1 + k) = 1) (c : ℕ → S[X]) (p : ℕ) :
    ψ (av_S2 S c p) = (1 + k) ^ (2 * (p - 1)) * ∑ n ∈ Finset.range p, ψ (c n) * Xi k ip ^ n := by
  unfold av_S2
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hu : (ip * (1 + k)) ^ (2 * n) = 1 := by rw [h1, one_pow]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, hψ]
  have e : (1 + k) ^ (2 * (p - 1)) = (1 + k) ^ (2 * (p - 1 - n)) * (1 + k) ^ (2 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  unfold Xi
  simp only [mul_pow, ← pow_mul] at hu ⊢
  linear_combination (-(ψ (c n) * k ^ n * (1 - k) ^ (2 * n) * (1 + k) ^ (2 * (p - 1 - n)))) * hu
lemma av_S1_hom {S R : Type*} [CommRing S] [CommRing R] (ψ : S[X] →+* R) (k im : R) (hψ : ψ X = k)
    (h2 : im * (1 - k) = 1) (c : ℕ → S[X]) (p : ℕ) :
    ψ (av_S1 S c p) = (1 - k) ^ (p - 1) * ∑ n ∈ Finset.range p, ψ (c n) * Xi2 k im ^ n := by
  unfold av_S1
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hu : (im * (1 - k)) ^ n = 1 := by rw [h2, one_pow]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, hψ]
  have e : (1 - k) ^ (p - 1) = (1 - k) ^ (p - 1 - n) * (1 - k) ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  unfold Xi2
  simp only [mul_pow, ← pow_mul] at hu ⊢
  linear_combination (-(ψ (c n) * k ^ (2 * n) * (1 + k) ^ n * (1 - k) ^ (p - 1 - n))) * hu
lemma av_W2 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    av_S2 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p
        * av_S2 (ZMod p) (fun n => (n : (ZMod p)[X]) * ((thz p u n : ℤ) : (ZMod p)[X])) p
      - av_S2 (ZMod p) (fun n => (n : (ZMod p)[X]) * ((u n : ℤ) : (ZMod p)[X])) p
        * av_S2 (ZMod p) (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) p
      + av_S2 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p ^ 2
      = (elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpX : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C p, ZMod.natCast_self, map_zero]
  have hinj : Function.Injective (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])) :=
    IsFractionRing.injective (ZMod p)[X] (FractionRing (ZMod p)[X])
  set ψ : (ZMod p)[X] →+* FractionRing (ZMod p)[X] := algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])
    with hψdef
  have hpK : ((p : ℕ) : FractionRing (ZMod p)[X]) = 0 := by
    rw [← map_natCast ψ p, hpX, map_zero]
  have hb0 : (1 + X : (ZMod p)[X]) ≠ 0 := by
    intro h
    have h1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h
    simp [coeff_one] at h1
  have hb : ψ (1 + X) ≠ 0 := by
    intro h
    apply hb0
    apply hinj
    rw [h, map_zero]
  have hbk : ψ (1 + X) = 1 + ψ X := by rw [map_add, map_one]
  obtain ⟨ip, hip⟩ : ∃ ip, ip = (ψ (1 + X))⁻¹ := ⟨_, rfl⟩
  have h1 : ip * (1 + ψ X) = 1 := by
    rw [hip, ← hbk]
    exact inv_mul_cancel₀ hb
  have hY : (1 + ψ X) ^ 4 * (1 - 11 * Xi (ψ X) ip - Xi (ψ X) ip ^ 2)
      = ψ (elM (ZMod p)) * ψ (elL (ZMod p)) ^ 2 := by
    unfold elM elL Xi
    simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat]
    linear_combination (-11 * ψ X * (1 - ψ X) ^ 2 * (1 + ψ X) ^ 2 * (ip * (1 + ψ X) + 1)
      - ψ X ^ 2 * (1 - ψ X) ^ 4 * (ip * (1 + ψ X) + 1) * ((ip * (1 + ψ X)) ^ 2 + 1)) * h1
  have hW := wronski_elem (B := FractionRing (ZMod p)[X]) p hp hp5 hpK u hu0 hu1 hur hup1z
    (Xi (ψ X) ip)
  unfold Fe Te Fe1 Te1 at hW
  apply hinj
  simp only [map_add, map_sub, map_mul, map_pow]
  rw [av_S2_hom ψ (ψ X) ip rfl h1, av_S2_hom ψ (ψ X) ip rfl h1, av_S2_hom ψ (ψ X) ip rfl h1,
    av_S2_hom ψ (ψ X) ip rfl h1]
  simp only [map_mul, map_natCast, map_intCast]
  rw [← hY, mul_pow ((1 + ψ X) ^ 4), ← pow_mul (1 + ψ X) 4 (p - 1), ← hW]
  have hB : (1 + ψ X) ^ (4 * (p - 1)) = (1 + ψ X) ^ (2 * (p - 1)) * (1 + ψ X) ^ (2 * (p - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hB]
  ring
lemma av_W1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    av_S1 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p
        * av_S1 (ZMod p) (fun n => (n : (ZMod p)[X]) * ((thz p u n : ℤ) : (ZMod p)[X])) p
      - av_S1 (ZMod p) (fun n => (n : (ZMod p)[X]) * ((u n : ℤ) : (ZMod p)[X])) p
        * av_S1 (ZMod p) (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) p
      + av_S1 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p ^ 2
      = (elM (ZMod p) ^ 2 * elL (ZMod p)) ^ (p - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpX : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C p, ZMod.natCast_self, map_zero]
  have hinj : Function.Injective (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])) :=
    IsFractionRing.injective (ZMod p)[X] (FractionRing (ZMod p)[X])
  set ψ : (ZMod p)[X] →+* FractionRing (ZMod p)[X] := algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])
    with hψdef
  have hpK : ((p : ℕ) : FractionRing (ZMod p)[X]) = 0 := by
    rw [← map_natCast ψ p, hpX, map_zero]
  have hb0 : (1 - X : (ZMod p)[X]) ≠ 0 := by
    intro h
    have h1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h
    simp [coeff_one] at h1
  have hb : ψ (1 - X) ≠ 0 := by
    intro h
    apply hb0
    apply hinj
    rw [h, map_zero]
  have hbk : ψ (1 - X) = 1 - ψ X := by rw [map_sub, map_one]
  obtain ⟨im, him⟩ : ∃ im, im = (ψ (1 - X))⁻¹ := ⟨_, rfl⟩
  have h2 : im * (1 - ψ X) = 1 := by
    rw [him, ← hbk]
    exact inv_mul_cancel₀ hb
  have hY : (1 - ψ X) ^ 2 * (1 - 11 * Xi2 (ψ X) im - Xi2 (ψ X) im ^ 2)
      = ψ (elM (ZMod p)) ^ 2 * ψ (elL (ZMod p)) := by
    unfold elM elL Xi2
    simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat]
    linear_combination (-11 * ψ X ^ 2 * (1 + ψ X) * (1 - ψ X)
      - ψ X ^ 4 * (1 + ψ X) ^ 2 * (im * (1 - ψ X) + 1)) * h2
  have hW := wronski_elem (B := FractionRing (ZMod p)[X]) p hp hp5 hpK u hu0 hu1 hur hup1z
    (Xi2 (ψ X) im)
  unfold Fe Te Fe1 Te1 at hW
  apply hinj
  simp only [map_add, map_sub, map_mul, map_pow]
  rw [av_S1_hom ψ (ψ X) im rfl h2, av_S1_hom ψ (ψ X) im rfl h2, av_S1_hom ψ (ψ X) im rfl h2,
    av_S1_hom ψ (ψ X) im rfl h2]
  simp only [map_mul, map_natCast, map_intCast]
  rw [← hY, mul_pow ((1 - ψ X) ^ 2), ← pow_mul (1 - ψ X) 2 (p - 1), ← hW]
  have hB : (1 - ψ X) ^ (2 * (p - 1)) = (1 - ψ X) ^ (p - 1) * (1 - ψ X) ^ (p - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hB]
  ring
noncomputable def Vp (p : ℕ) (u : ℕ → ℤ) : (ZMod p)[X] :=
  2 * elM (ZMod p) ^ p * ((2 * Psm p * (1 + X) ^ p - 2 * Psp p * (1 - X) ^ p) * Pl2 (ZMod p) u p
      + ((1 - X) * (1 + X)) ^ p * Ql2 (ZMod p) p u)
    - elL (ZMod p) ^ p * ((Psp p * (1 - X) ^ p - Psm p * (1 + X) ^ p) * Pl2 (ZMod p) u p
      + ((1 - X) * (1 + X)) ^ p * Ql1 (ZMod p) p u)
theorem wr1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    X * (1 - X) * (1 + X) * (Pl2 (ZMod p) u p * derivative (Ql2 (ZMod p) p u)
        - derivative (Pl2 (ZMod p) u p) * Ql2 (ZMod p) p u)
      = elL (ZMod p) * ((elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1) - Pl2 (ZMod p) u p ^ 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpX : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C p, ZMod.natCast_self, map_zero]
  have dF := av_S2_der p hpX (fun n => ((u n : ℤ) : (ZMod p)[X])) (fun n => by simp)
  have dT := av_S2_der p hpX (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) (fun n => by simp)
  have W := av_W2 p hp hp5 u hu0 hu1 hur hup1z
  have eF : Pl2 (ZMod p) u p = av_S2 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p := rfl
  have eT : Ql2 (ZMod p) p u = av_S2 (ZMod p) (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) p := rfl
  rw [eF, eT]
  linear_combination av_S2 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p * dT
    - av_S2 (ZMod p) (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) p * dF + elL (ZMod p) * W
theorem wr2 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    X * (1 - X) * (1 + X) * (Pl2 (ZMod p) u p * derivative (Ql1 (ZMod p) p u)
        - derivative (Pl2 (ZMod p) u p) * Ql1 (ZMod p) p u)
      = 2 * elM (ZMod p) * ((elM (ZMod p) ^ 2 * elL (ZMod p)) ^ (p - 1) - Pl2 (ZMod p) u p ^ 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpX : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C p, ZMod.natCast_self, map_zero]
  rw [← Pl_eq p hp hp2 u hu0 hu1 hur hup hu2p]
  have dF := av_S1_der p hpX (fun n => ((u n : ℤ) : (ZMod p)[X])) (fun n => by simp)
  have dG := av_S1_der p hpX (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) (fun n => by simp)
  have W := av_W1 p hp hp5 u hu0 hu1 hur hup1z
  have eF : Pl1 (ZMod p) u p = av_S1 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p := rfl
  have eG : Ql1 (ZMod p) p u = av_S1 (ZMod p) (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) p := rfl
  rw [eF, eG]
  linear_combination av_S1 (ZMod p) (fun n => ((u n : ℤ) : (ZMod p)[X])) p * dG
    - av_S1 (ZMod p) (fun n => ((thz p u n : ℤ) : (ZMod p)[X])) p * dF + 2 * elM (ZMod p) * W
theorem V_der (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    Pl2 (ZMod p) u p * derivative (Vp p u) = derivative (Pl2 (ZMod p) u p) * Vp p u := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have w1 := wr1 p hp hp5 u hu0 hu1 hur hup1z
  have w2 := wr2 p hp hp5 u hu0 hu1 hur hup hu2p hup1z
  have dMp := av_der_pow_p p (elM (ZMod p))
  have dLp := av_der_pow_p p (elL (ZMod p))
  have dap := av_der_pow_p p (1 - X)
  have dbp := av_der_pow_p p (1 + X)
  have dabp := av_der_pow_p p ((1 - X) * (1 + X))
  have dPp := Psp_der p hp
  have dPm := Psm_der p hp hp2
  have ha := av_frob_a p
  have hb := av_frob_b p
  have ra : (1 - X : (ZMod p)[X]) * (1 - X) ^ (p - 1) = 1 - X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, ha]
  have rb : (1 + X : (ZMod p)[X]) * (1 + X) ^ (p - 1) = 1 + X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hb]
  have rx : (X : (ZMod p)[X]) * X ^ (p - 1) = X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
  have hP : X * (1 - X) * (1 + X) * (2 * (-(1 - X) ^ (p - 1) + X ^ (p - 1)) * (1 + X) ^ p
        - 2 * ((1 + X) ^ (p - 1) - X ^ (p - 1)) * (1 - X) ^ p)
        - ((1 - X) * (1 + X)) ^ p * elL (ZMod p)
      = -((1 - X) * (1 + X)) * elL (ZMod p) ^ p := by
    rw [mul_pow, ha, hb, av_frob_L p]
    unfold elL
    generalize (X : (ZMod p)[X]) ^ (p - 1) = x1 at rx ⊢
    generalize (1 - X : (ZMod p)[X]) ^ (p - 1) = a1 at ra ⊢
    generalize (1 + X : (ZMod p)[X]) ^ (p - 1) = b1 at rb ⊢
    generalize (X : (ZMod p)[X]) ^ p = κ at ra rb rx ⊢
    linear_combination (-2 * X * (1 + X) * (1 + κ)) * ra + (4 * (1 - X) * (1 + X)) * rx
      + (-2 * X * (1 - X) * (1 - κ)) * rb
  have hQ : X * (1 - X) * (1 + X) * (((1 + X) ^ (p - 1) - X ^ (p - 1)) * (1 - X) ^ p
        - (-(1 - X) ^ (p - 1) + X ^ (p - 1)) * (1 + X) ^ p)
        - 2 * ((1 - X) * (1 + X)) ^ p * elM (ZMod p)
      = -2 * ((1 - X) * (1 + X)) * elM (ZMod p) ^ p := by
    rw [mul_pow, ha, hb, av_frob_M p]
    unfold elM
    generalize (X : (ZMod p)[X]) ^ (p - 1) = x1 at rx ⊢
    generalize (1 - X : (ZMod p)[X]) ^ (p - 1) = a1 at ra ⊢
    generalize (1 + X : (ZMod p)[X]) ^ (p - 1) = b1 at rb ⊢
    generalize (X : (ZMod p)[X]) ^ p = κ at ra rb rx ⊢
    linear_combination (X * (1 + X) * (1 + κ)) * ra + (-2 * (1 - X) * (1 + X)) * rx
      + (X * (1 - X) * (1 - κ)) * rb
  have hc : elM (ZMod p) ^ p * elL (ZMod p) * (elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1)
      = elL (ZMod p) ^ p * elM (ZMod p) * (elM (ZMod p) ^ 2 * elL (ZMod p)) ^ (p - 1) := by
    have h := av_hc (elM (ZMod p)) (elL (ZMod p)) (p - 1)
    rwa [Nat.sub_add_cancel hp.one_le] at h
  have hD : (X * (1 - X) * (1 + X) : (ZMod p)[X]) ≠ 0 := by
    intro h
    have h1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h
    simp only [show (X * (1 - X) * (1 + X) : (ZMod p)[X]) = X - X ^ 3 by ring] at h1
    simp [coeff_X, coeff_X_pow] at h1
  have key : X * (1 - X) * (1 + X) * (Pl2 (ZMod p) u p * derivative (Vp p u)
      - derivative (Pl2 (ZMod p) u p) * Vp p u) = 0 := by
    unfold Vp
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_ofNat, dMp, dLp, dap, dbp,
      dabp, dPp, dPm]
    generalize (elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1) = W1 at w1 hc
    generalize (elM (ZMod p) ^ 2 * elL (ZMod p)) ^ (p - 1) = W2 at w2 hc
    linear_combination (2 * elM (ZMod p) ^ p * ((1 - X) * (1 + X)) ^ p) * w1
      - (elL (ZMod p) ^ p * ((1 - X) * (1 + X)) ^ p) * w2
      + (2 * elM (ZMod p) ^ p * Pl2 (ZMod p) u p ^ 2) * hP
      - (elL (ZMod p) ^ p * Pl2 (ZMod p) u p ^ 2) * hQ
      + (2 * ((1 - X) * (1 + X)) ^ p) * hc
  have h2 := (mul_eq_zero.mp key).resolve_left hD
  exact sub_eq_zero.mp h2
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
section Summe
variable {R : Type*} [CommRing R]
noncomputable def NN (u : ℕ → ℤ) (X y : R) (M : ℕ) : R :=
  ∑ n ∈ Finset.range M, ((u n : ℤ) : R) * Tc (bh X y) (ch X y) n * ee X y ^ (2 * (M - 1 - n))
lemma NN_succ (u : ℕ → ℤ) (X y : R) (M : ℕ) :
    NN u X y (M + 1) = ee X y ^ 2 * NN u X y M + ((u M : ℤ) : R) * Tc (bh X y) (ch X y) M := by
  unfold NN
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [show 2 * (M + 1 - 1 - n) = 2 * (M - 1 - n) + 2 by omega, pow_add]
    ring
  · rw [show 2 * (M + 1 - 1 - M) = 0 by omega, pow_zero, mul_one]
lemma Lt_sq_ee {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1) (hy : D y = 0) (m f : R) :
    Lt D X y (m + 1 + 1) (ee X y ^ 2 * f) = ee X y ^ 2 * Lt D X y m f := by
  rw [pow_two, mul_assoc, Lt_mul_ee hD X y hX hy, Lt_mul_ee hD X y hX hy, mul_assoc]
theorem Lt_NN [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1)
    (hy : D y = 0) (hc : ch X y ≠ 0) (hΔ : bh X y ^ 2 - 4 * ch X y ≠ 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (M : ℕ) :
    Lt D X y (2 * (M : R) + 1) (NN u X y (M + 1))
      = -X * ((M : R) + 1) ^ 2 * (((u (M + 1) : ℤ) : R) * ee X y ^ 2 * Tc (bh X y) (ch X y) M
          + ((u M : ℤ) : R) * Tc (bh X y) (ch X y) (M + 1)) := by
  induction M with
  | zero =>
    have h1 : NN u X y 1 = Tc (bh X y) (ch X y) 0 := by
      simp [NN, hu0]
    have h2 := stern_zero hD X y
    rw [h1]
    simp only [Nat.cast_zero, mul_zero, zero_add, hu0, hu1]
    rw [h2]
    push_cast
    ring
  | succ M ih =>
    have e1 : (2 * ((M + 1 : ℕ) : R) + 1) = (2 * (M : R) + 1) + 1 + 1 := by push_cast; ring
    have e2 : (2 * ((M + 1 : ℕ) : R) + 1) = 2 * (M : R) + 3 := by push_cast; ring
    have s1 : Lt D X y (2 * ((M + 1 : ℕ) : R) + 1) (ee X y ^ 2 * NN u X y (M + 1))
        = ee X y ^ 2 * Lt D X y (2 * (M : R) + 1) (NN u X y (M + 1)) := by
      rw [e1]; exact Lt_sq_ee hD X y hX hy _ _
    have s2 : Lt D X y (2 * ((M + 1 : ℕ) : R) + 1) (((u (M + 1) : ℤ) : R) * Tc (bh X y) (ch X y) (M + 1))
        = ((u (M + 1) : ℤ) : R) * Lt D X y (2 * (M : R) + 3) (Tc (bh X y) (ch X y) (M + 1)) := by
      rw [e2]; exact Lt_int_mul hD X y _ _ _
    rw [NN_succ, Lt_add, s1, s2, ih, stern_succ hD X y hX hy hc hΔ M]
    have hr := congrArg (Int.cast : ℤ → R) (hur M)
    simp only [show M + 1 + 1 = M + 2 from rfl]
    push_cast at hr ⊢
    linear_combination (X * ee X y ^ 2 * Tc (bh X y) (ch X y) (M + 1)) * hr
lemma Lt_map {R' : Type*} [CommRing R'] (Φ : R →+* R') {D : R →+ R} {D' : R' →+ R'}
    (hΦ : ∀ f, Φ (D f) = D' (Φ f)) (X y m f : R) :
    Φ (Lt D X y m f) = Lt D' (Φ X) (Φ y) (Φ m) (Φ f) := by
  unfold Lt phi ee
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hΦ]
lemma bh_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (X y : R) : Φ (bh X y) = bh (Φ X) (Φ y) := by
  unfold bh
  simp only [map_sub, map_add, map_mul, map_ofNat, map_one]
lemma ch_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (X y : R) : Φ (ch X y) = ch (Φ X) (Φ y) := by
  unfold ch phi
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
lemma ee_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (X y : R) : Φ (ee X y) = ee (Φ X) (Φ y) := by
  unfold ee
  simp only [map_add, map_mul, map_one]
lemma NN_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (u : ℕ → ℤ) (X y : R) (M : ℕ) :
    Φ (NN u X y M) = NN u (Φ X) (Φ y) M := by
  unfold NN
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [map_mul, map_pow, map_intCast, Tc_map, bh_map, ch_map, ee_map]
end Summe
section Poly
noncomputable def dX (S : Type*) [CommRing S] : S[X] →+ S[X] :=
  (derivative : S[X] →ₗ[S] S[X]).toAddMonoidHom
lemma dX_apply {S : Type*} [CommRing S] (f : S[X]) : dX S f = derivative f := rfl
lemma isDer_dX (S : Type*) [CommRing S] : IsDer (dX S) := by
  intro a b
  simp only [dX_apply, derivative_mul]
  ring
noncomputable def ev12 : ℤ[X][X] →+* ℤ := (evalRingHom (2 : ℤ)).comp (evalRingHom (1 : ℤ[X]))
lemma ch_ne : ch (X : ℤ[X][X]) (C X) ≠ 0 := by
  intro h
  have h2 := congrArg ev12 h
  simp only [ev12, ch, phi, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_sub, eval_pow, eval_X,
    eval_C, eval_one, eval_ofNat, map_zero] at h2
  norm_num at h2
lemma dl_ne : bh (X : ℤ[X][X]) (C X) ^ 2 - 4 * ch (X : ℤ[X][X]) (C X) ≠ 0 := by
  intro h
  have h2 := congrArg ev12 h
  simp only [ev12, bh, ch, phi, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_sub, eval_add, eval_pow,
    eval_X, eval_C, eval_one, eval_ofNat, map_zero] at h2
  norm_num at h2
noncomputable def spec {A : Type*} [CommRing A] (y0 : A) : ℤ[X][X] →+* A[X] :=
  mapRingHom (eval₂RingHom (Int.castRingHom A) y0)
lemma spec_X {A : Type*} [CommRing A] (y0 : A) : spec y0 (X : ℤ[X][X]) = X := by
  simp [spec]
lemma spec_CX {A : Type*} [CommRing A] (y0 : A) : spec y0 (C X : ℤ[X][X]) = C y0 := by
  simp [spec]
lemma spec_dX {A : Type*} [CommRing A] (y0 : A) (f : ℤ[X][X]) : spec y0 (dX ℤ[X] f) = dX A (spec y0 f) := by
  simp only [spec, dX_apply, coe_mapRingHom, derivative_map]
theorem Lt_NN_poly {A : Type*} [CommRing A] (y0 : A) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (M : ℕ) :
    Lt (dX A) X (C y0) (2 * (M : A[X]) + 1) (NN u X (C y0) (M + 1))
      = -X * ((M : A[X]) + 1) ^ 2 * (((u (M + 1) : ℤ) : A[X]) * ee X (C y0) ^ 2
            * Tc (bh X (C y0)) (ch X (C y0)) M
          + ((u M : ℤ) : A[X]) * Tc (bh X (C y0)) (ch X (C y0)) (M + 1)) := by
  have h := Lt_NN (isDer_dX ℤ[X]) (X : ℤ[X][X]) (C X) (by simp [dX_apply]) (by simp [dX_apply])
    ch_ne dl_ne u hu0 hu1 hur M
  have h2 := congrArg (spec y0) h
  rw [Lt_map (spec y0) (spec_dX y0), NN_map] at h2
  simp only [map_mul, map_add, map_neg, map_pow, map_one, map_ofNat, map_natCast, map_intCast, Tc_map,
    bh_map, ch_map, ee_map, spec_X, spec_CX] at h2
  exact h2
end Poly
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
section Grad
lemma Tc_zero_right {R : Type*} [CommRing R] (β : R) (n : ℕ) : Tc β 0 n = β ^ n := by
  unfold Tc
  have h : (X ^ 2 + C β * X + C 0 : R[X]) ^ n = X ^ n * (X + C β) ^ n := by
    rw [← mul_pow]; congr 1; rw [C_0]; ring
  rw [h, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow, eval_add,
    eval_X, eval_C, zero_add]
variable {A : Type*} [CommRing A]
def Fe' (u : ℕ → ℤ) (M : ℕ) (x : A) : A := ∑ n ∈ Finset.range M, ((u n : ℤ) : A) * x ^ n
lemma bh_explicit (y : A) :
    bh (X : A[X]) (C y) = C (-y) * X ^ 2 + C (1 - y ^ 2 - 22 * y) * X + C y := by
  unfold bh
  simp only [map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring
lemma dl_explicit (y : A) :
    bh (X : A[X]) (C y) ^ 2 - 4 * ch (X : A[X]) (C y)
      = C (y ^ 2) * X ^ 4 + C (-(2 * y * (y ^ 2 - 1))) * X ^ 3 + C ((y ^ 2 - 1) ^ 2 - 2 * y ^ 2) * X ^ 2
        + C (2 * y * (y ^ 2 - 1)) * X + C (y ^ 2) := by
  unfold bh ch phi
  simp only [map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring
lemma bh_deg (y : A) : (bh (X : A[X]) (C y)).natDegree ≤ 2 := by
  rw [bh_explicit]; compute_degree
lemma bh_coeff (y : A) : (bh (X : A[X]) (C y)).coeff 2 = -y := by
  rw [bh_explicit]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
lemma dl_deg (y : A) : (bh (X : A[X]) (C y) ^ 2 - 4 * ch (X : A[X]) (C y)).natDegree ≤ 4 := by
  rw [dl_explicit]; compute_degree
lemma dl_coeff (y : A) : (bh (X : A[X]) (C y) ^ 2 - 4 * ch (X : A[X]) (C y)).coeff 4 = y ^ 2 := by
  rw [dl_explicit]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
lemma th_deg_coeff (n : ℕ) :
    (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) n).natDegree ≤ 2 * n
    ∧ (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) n).coeff (2 * n) = (-X) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [Tc_zero]; simp
    · show (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) 1).natDegree ≤ 2
        ∧ (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) 1).coeff 2 = (-X) ^ 1
      rw [Tc_one]
      exact ⟨bh_deg _, by rw [bh_coeff]; ring⟩
    · show (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)).natDegree ≤ 2 * (k + 2)
        ∧ (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)).coeff (2 * (k + 2))
          = (-X) ^ (k + 2)
      obtain ⟨d1, c1⟩ := ih (k + 1) (by omega)
      obtain ⟨d0, c0⟩ := ih k (by omega)
      have r := Tc_rec (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) k
      have hc : ((k : ℤ[X]) + 2) ≠ 0 := by
        have h : ((k + 2 : ℕ) : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at h
        exact h
      have e : C ((k : ℤ[X]) + 2) * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)
          = C (2 * (k : ℤ[X]) + 3) * (bh (X : ℤ[X][X]) (C X)
              * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 1))
            - C ((k : ℤ[X]) + 1) * ((bh (X : ℤ[X][X]) (C X) ^ 2 - 4 * ch (X : ℤ[X][X]) (C X))
              * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) k) := by
        simp only [map_add, map_mul, map_natCast, map_ofNat, map_one]
        linear_combination r
      have hd : (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)).natDegree ≤ 2 * (k + 2) := by
        rw [← natDegree_C_mul hc, e]
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (bh_deg _) d1).trans (by omega))
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (dl_deg _) d0).trans (by omega))
      refine ⟨hd, ?_⟩
      have hcoef := congrArg (fun q : ℤ[X][X] => q.coeff (2 * (k + 2))) e
      simp only [coeff_C_mul, coeff_sub] at hcoef
      have m1 : (bh (X : ℤ[X][X]) (C X)
          * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 1)).coeff (2 * (k + 2))
          = -X * (-X) ^ (k + 1) := by
        rw [show 2 * (k + 2) = 2 + 2 * (k + 1) by ring, coeff_mul_add_eq_of_natDegree_le (bh_deg _) d1, bh_coeff, c1]
      have m0 : ((bh (X : ℤ[X][X]) (C X) ^ 2 - 4 * ch (X : ℤ[X][X]) (C X))
          * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) k).coeff (2 * (k + 2))
          = X ^ 2 * (-X) ^ k := by
        rw [show 2 * (k + 2) = 4 + 2 * k by ring, coeff_mul_add_eq_of_natDegree_le (dl_deg _) d0, dl_coeff, c0]
      rw [m1, m0] at hcoef
      apply mul_left_cancel₀ hc
      rw [hcoef]
      ring
lemma That_spec (y0 : A) (n : ℕ) :
    Tc (bh (X : A[X]) (C y0)) (ch (X : A[X]) (C y0)) n
      = spec y0 (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) n) := by
  rw [Tc_map, bh_map, ch_map, spec_X, spec_CX]
lemma That_deg (y0 : A) (n : ℕ) :
    (Tc (bh (X : A[X]) (C y0)) (ch (X : A[X]) (C y0)) n).natDegree ≤ 2 * n := by
  rw [That_spec]
  unfold spec
  rw [coe_mapRingHom]
  exact natDegree_map_le.trans (th_deg_coeff n).1
lemma That_coeff (y0 : A) (n : ℕ) :
    (Tc (bh (X : A[X]) (C y0)) (ch (X : A[X]) (C y0)) n).coeff (2 * n) = (-y0) ^ n := by
  rw [That_spec]
  unfold spec
  rw [coe_mapRingHom, coeff_map, (th_deg_coeff n).2, coe_eval₂RingHom, eval₂_pow, eval₂_neg, eval₂_X]
lemma ee_deg (y0 : A) : (ee (X : A[X]) (C y0)).natDegree ≤ 1 := by
  unfold ee; compute_degree
lemma ee_coeff_one (y0 : A) : (ee (X : A[X]) (C y0)).coeff 1 = y0 := by
  unfold ee
  simp only [coeff_add, coeff_one, coeff_C_mul_X]
  norm_num
lemma NN_deg (u : ℕ → ℤ) (y0 : A) (p : ℕ) :
    (NN u (X : A[X]) (C y0) p).natDegree ≤ 2 * (p - 1) := by
  unfold NN
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have h0 : (((u n : ℤ) : A[X])).natDegree ≤ 0 := by simp
  have e1 := natDegree_mul_le_of_le h0 (That_deg y0 n)
  have e2 := natDegree_mul_le_of_le e1 (natDegree_pow_le_of_le (2 * (p - 1 - n)) (ee_deg y0))
  exact e2.trans (by omega)
lemma NN_coeff_top (u : ℕ → ℤ) (y0 : A) (p : ℕ) :
    (NN u (X : A[X]) (C y0) p).coeff (2 * (p - 1))
      = ∑ n ∈ Finset.range p, ((u n : ℤ) : A) * (-y0) ^ n * y0 ^ (2 * (p - 1 - n)) := by
  unfold NN
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have h0 : (((u n : ℤ) : A[X])).natDegree ≤ 0 := by simp
  have e1 := natDegree_mul_le_of_le h0 (That_deg y0 n)
  have e3 : ((ee (X : A[X]) (C y0)) ^ (2 * (p - 1 - n))).natDegree ≤ 2 * (p - 1 - n) :=
    (natDegree_pow_le_of_le _ (ee_deg y0)).trans (by omega)
  have e4 := coeff_pow_of_natDegree_le (m := 2 * (p - 1 - n)) (ee_deg y0)
  rw [mul_one] at e4
  rw [show 2 * (p - 1) = (0 + 2 * n) + 2 * (p - 1 - n) by omega, coeff_mul_add_eq_of_natDegree_le e1 e3,
    coeff_mul_add_eq_of_natDegree_le h0 (That_deg y0 n), That_coeff, e4, ee_coeff_one,
    intCast_coeff_zero]
lemma NN_coeff_zero (u : ℕ → ℤ) (y0 : A) (p : ℕ) :
    (NN u (X : A[X]) (C y0) p).coeff 0 = Fe' u p y0 := by
  rw [coeff_zero_eq_eval_zero]
  have h := NN_map (evalRingHom (0 : A)) u (X : A[X]) (C y0) p
  simp only [coe_evalRingHom, eval_X, eval_C] at h
  rw [h]
  unfold NN Fe'
  apply Finset.sum_congr rfl
  intro n _
  have hb : bh (0 : A) y0 = y0 := by unfold bh; ring
  have hc : ch (0 : A) y0 = 0 := by unfold ch; ring
  have he : ee (0 : A) y0 = 1 := by unfold ee; ring
  rw [hb, hc, he, Tc_zero_right, one_pow, mul_one]
end Grad
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
section SatzI
lemma ee_cancel {B : Type*} [CommRing B] (y : B) (f : B[X]) (h : ee (X : B[X]) (C y) * f = 0) :
    f = 0 := by
  have h' : f + C y * (X * f) = 0 := by
    rw [← h]; unfold ee; ring
  ext n
  rw [coeff_zero]
  induction n with
  | zero =>
    have h0 := congrArg (fun q : B[X] => q.coeff 0) h'
    simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero, coeff_zero] at h0
    exact h0
  | succ n ih =>
    have h1 := congrArg (fun q : B[X] => q.coeff (n + 1)) h'
    simp only [coeff_add, coeff_C_mul, coeff_X_mul, ih, mul_zero, add_zero, coeff_zero] at h1
    exact h1
lemma Lt_zero_eq {B : Type*} [CommRing B] (y : B) (f : B[X]) :
    Lt (dX B) X (C y) 0 f = ee X (C y) ^ 2 * Lp f := by
  unfold Lt Lp phi
  simp only [dX_apply]
  ring
lemma Lt_neg_one {B : Type*} [CommRing B] (y : B) (g : B[X]) (h : Lt (dX B) X (C y) (-1) g = 0) :
    Lp (ee X (C y) * g) = 0 := by
  have h1 := Lt_mul_ee (isDer_dX B) (X : B[X]) (C y) (by simp [dX_apply]) (by simp [dX_apply]) (-1) g
  rw [h, mul_zero, show (-1 : B[X]) + 1 = 0 by ring, Lt_zero_eq, pow_two, mul_assoc] at h1
  exact ee_cancel y _ (ee_cancel y _ h1)
lemma FF_coeff' {B : Type*} [CommRing B] (u : ℕ → ℤ) (M n : ℕ) (hn : n < M) :
    (FF u M : B[X]).coeff n = ((u n : ℤ) : B) := by
  unfold FF
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hn) h
lemma eval_FF' {B : Type*} [CommRing B] (u : ℕ → ℤ) (M : ℕ) (x : B) :
    eval x (FF u M : B[X]) = Fe' u M x := by
  unfold FF Fe'
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul, eval_pow, eval_X, eval_C]
lemma ee_mul_coeff_zero {B : Type*} [CommRing B] (y : B) (f : B[X]) :
    (ee (X : B[X]) (C y) * f).coeff 0 = f.coeff 0 := by
  have h : ee (X : B[X]) (C y) * f = f + C y * (X * f) := by unfold ee; ring
  rw [h, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
lemma ee_mul_coeff_succ {B : Type*} [CommRing B] (y : B) (f : B[X]) (m : ℕ) :
    (ee (X : B[X]) (C y) * f).coeff (m + 1) = f.coeff (m + 1) + y * f.coeff m := by
  have h : ee (X : B[X]) (C y) * f = f + C y * (X * f) := by unfold ee; ring
  rw [h, coeff_add, coeff_C_mul, coeff_X_mul]
lemma solB {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : ((p : ℕ) : B) = 0) (u : ℕ → ℤ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (y : B) (g : B[X]) (hdeg : g.natDegree ≤ 2 * (p - 1)) (hL : Lt (dX B) X (C y) (-1) g = 0) :
    ee X (C y) * g = (C (g.coeff 0) + C ((ee X (C y) * g).coeff p) * X ^ p) * FF u p := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hd : (ee (X : B[X]) (C y) * g).natDegree ≤ 2 * p - 1 := by
    have e1 := natDegree_mul_le_of_le (ee_deg y) hdeg
    omega
  have h := sol_Lp p hp hpB u hu0 hu1 hur (ee X (C y) * g) hd (Lt_neg_one y g hL)
  rw [ee_mul_coeff_zero] at h
  exact h
theorem satz_I {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hann : ∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ∃ c : A, ((u (p - 1) : ℤ) : A) = 1 + ((p : ℕ) : A) * c)
    (x y yi ei : A) (hyi : yi * y = 1) (hei : ei * (1 + y * x) = 1)
    (hFy : ∃ c : A, Fe' u p y = ((p : ℕ) : A) * c) (hFy' : ∃ c : A, Fe' u p (-yi) = ((p : ℕ) : A) * c)
    (hFx : ∃ c : A, Fe' u p x = ((p : ℕ) : A) * c) :
    eval x (NN u (X : A[X]) (C y) p) = 0 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpe : p - 1 + 1 = p := by omega
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hrh⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hrhp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hrh, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_span_singleton_self _
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hrh, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have hin : ∀ b : A, ρ (((p : ℕ) : A) * b) = 0 := by
    intro b
    rw [map_mul, map_natCast, hrhp, zero_mul]
  have hannρ : ∀ a : A, ((p : ℕ) : A) * a = 0 → ρ a = 0 := by
    intro a ha
    obtain ⟨b, hb⟩ := hann a ha
    rw [hb]; exact hin b
  obtain ⟨Ψ, hPs⟩ : ∃ Ψ : A[X] →+* (A ⧸ I)[X], Ψ = mapRingHom ρ := ⟨_, rfl⟩
  have hPsc : ∀ (f : A[X]) (n : ℕ), (Ψ f).coeff n = ρ (f.coeff n) := by
    intro f n; rw [hPs, coe_mapRingHom, coeff_map]
  have hPsd : ∀ f, Ψ (dX A f) = dX (A ⧸ I) (Ψ f) := by
    intro f; simp only [hPs, dX_apply, coe_mapRingHom, derivative_map]
  have hPsX : Ψ X = X := by rw [hPs, coe_mapRingHom, Polynomial.map_X]
  have hPsC : ∀ a, Ψ (C a) = C (ρ a) := by intro a; rw [hPs, coe_mapRingHom, Polynomial.map_C]
  have hPseval : ∀ f : A[X], eval (ρ x) (Ψ f) = ρ (eval x f) := by
    intro f; rw [hPs, coe_mapRingHom, eval_map, eval₂_at_apply]
  have hpX : ((p : ℕ) : (A ⧸ I)[X]) = 0 := by
    rw [← map_natCast (C : (A ⧸ I) →+* (A ⧸ I)[X]) p, hrhp, C_0]
  have hm1 : Ψ (2 * ((p - 1 : ℕ) : A[X]) + 1) = -1 := by
    have h3 : ((p - 1 : ℕ) : (A ⧸ I)[X]) + 1 = 0 := by rw [← Nat.cast_add_one, hpe, hpX]
    rw [map_add, map_mul, map_ofNat, map_natCast, map_one]
    linear_combination 2 * h3
  have key : ∀ g : A[X], Ψ (Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) g) = 0 →
      (Ψ g).natDegree ≤ 2 * (p - 1) →
      ee X (C (ρ y)) * Ψ g
        = (C ((Ψ g).coeff 0) + C ((ee X (C (ρ y)) * Ψ g).coeff p) * X ^ p) * FF u p := by
    intro g hg hdeg
    rw [Lt_map Ψ hPsd, hPsX, hPsC, hm1] at hg
    exact solB p hp hrhp u hu0 hu1 hur (ρ y) (Ψ g) hdeg hg
  obtain ⟨N, hN⟩ : ∃ N : A[X], N = NN u (X : A[X]) (C y) p := ⟨_, rfl⟩
  rw [← hN]
  have hNdeg : N.natDegree ≤ 2 * (p - 1) := by rw [hN]; exact NN_deg u y p
  have hLt : Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) N = 0 := by
    have h := Lt_NN_poly y u hu0 hu1 hur (p - 1)
    rw [hpe] at h
    have h3 : ((p - 1 : ℕ) : A[X]) + 1 = C ((p : ℕ) : A) := by
      rw [← Nat.cast_add_one, hpe, map_natCast]
    rw [hN, h, h3, ← C_pow, hpp, C_0]
    ring
  have hPsN : Ψ N = 0 := by
    have hd : (Ψ N).natDegree ≤ 2 * (p - 1) := by
      rw [hPs, coe_mapRingHom]; exact natDegree_map_le.trans hNdeg
    have hG := key N (by rw [hLt, map_zero]) hd
    have h0 : (Ψ N).coeff 0 = 0 := by
      obtain ⟨c, hc⟩ := hFy
      rw [hPsc, hN, NN_coeff_zero, hc]; exact hin c
    rw [h0, C_0, zero_add] at hG
    have hc1 : (ee X (C (ρ y)) * Ψ N).coeff (2 * (p - 1) + 1)
        = (C ((ee X (C (ρ y)) * Ψ N).coeff p) * X ^ p * FF u p).coeff (2 * (p - 1) + 1) :=
      congrArg (fun q : (A ⧸ I)[X] => q.coeff (2 * (p - 1) + 1)) hG
    have hl : (ee X (C (ρ y)) * Ψ N).coeff (2 * (p - 1) + 1) = 0 := by
      rw [ee_mul_coeff_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_add, hPsc, hN, NN_coeff_top]
      obtain ⟨c, hc⟩ := hFy'
      have hs : ∑ n ∈ Finset.range p, ((u n : ℤ) : A) * (-y) ^ n * y ^ (2 * (p - 1 - n))
          = y ^ (2 * (p - 1)) * Fe' u p (-yi) := by
        unfold Fe'
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_range.mp hn
        have h1 : yi ^ n * y ^ n = 1 := by rw [← mul_pow, hyi, one_pow]
        rw [show 2 * (p - 1) = 2 * (p - 1 - n) + 2 * n by omega, pow_add y (2 * (p - 1 - n)) (2 * n), neg_pow y, neg_pow yi]
        linear_combination (-(((u n : ℤ) : A) * y ^ (2 * (p - 1 - n)) * ((-1) ^ n * y ^ n))) * h1
      rw [hs, hc, map_mul, hin c, mul_zero, mul_zero]
    have hr : (C ((ee X (C (ρ y)) * Ψ N).coeff p) * X ^ p * FF u p).coeff (2 * (p - 1) + 1)
        = (ee X (C (ρ y)) * Ψ N).coeff p := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
        show 2 * (p - 1) + 1 - p = p - 1 by omega, FF_coeff' u p (p - 1) (by omega)]
      obtain ⟨c, hc⟩ := hup1
      have h1 : ((u (p - 1) : ℤ) : A ⧸ I) = 1 := by
        rw [← map_intCast ρ, hc, map_add, map_one, hin c, add_zero]
      rw [h1, mul_one]
    rw [hl, hr] at hc1
    rw [← hc1, C_0, zero_mul, zero_mul] at hG
    exact ee_cancel (ρ y) _ hG
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : A[X], n₁ * C ((p : ℕ) : A) = N := by
    have hmem : N ∈ Ideal.map (C : A →+* A[X]) I := by
      rw [Ideal.mem_map_C_iff]
      intro n
      have h := hPsc N n
      rw [hPsN, coeff_zero] at h
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hrh]
      exact h.symm
    rw [hI, Ideal.map_span, Set.image_singleton] at hmem
    exact Ideal.mem_span_singleton'.mp hmem
  have hcoefN : ∀ m, N.coeff m = ((p : ℕ) : A) * n₁.coeff m := by
    intro m; rw [← hn₁, coeff_mul_C, mul_comm]
  have hLt1 : Ψ (Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) n₁) = 0 := by
    have hz : (((p : ℕ) : ℤ) : A[X]) * Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) n₁ = 0 := by
      rw [← Lt_int_mul (isDer_dX A)]
      have e : (((p : ℕ) : ℤ) : A[X]) * n₁ = N := by
        rw [← hn₁, Int.cast_natCast, ← map_natCast (C : A →+* A[X]) p, mul_comm]
      rw [e]; exact hLt
    ext m
    rw [hPsc, coeff_zero]
    apply hannρ
    have h := congrArg (fun q : A[X] => q.coeff m) hz
    simp only [Int.cast_natCast, coeff_natCast_mul, coeff_zero] at h
    exact h
  have hd1 : (Ψ n₁).natDegree ≤ 2 * (p - 1) := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hPsc]
    apply hannρ
    rw [← hcoefN]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hNdeg hm)
  have hG1 := key n₁ hLt1 hd1
  have hev := congrArg (eval (ρ x)) hG1
  have hFxB : eval (ρ x) (FF u p : (A ⧸ I)[X]) = 0 := by
    obtain ⟨c, hc⟩ := hFx
    rw [eval_FF']
    have h : ρ (Fe' u p x) = Fe' u p (ρ x) := by
      unfold Fe'
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [map_mul, map_pow, map_intCast]
    rw [← h, hc]; exact hin c
  rw [eval_mul, eval_mul, hFxB, mul_zero, hPseval] at hev
  have he : eval (ρ x) (ee (X : (A ⧸ I)[X]) (C (ρ y))) = ρ (1 + y * x) := by
    unfold ee
    rw [eval_add, eval_one, eval_mul, eval_C, eval_X, map_add, map_one, map_mul]
  rw [he, ← map_mul] at hev
  have h1 : ρ (eval x n₁) = 0 := by
    have h2 : ρ (ei * ((1 + y * x) * eval x n₁)) = 0 := by rw [map_mul, hev, mul_zero]
    have h3 : ei * ((1 + y * x) * eval x n₁) = eval x n₁ := by linear_combination (eval x n₁) * hei
    rwa [h3] at h2
  obtain ⟨d, hd⟩ := hker _ h1
  rw [← hn₁, eval_mul, eval_C, hd]
  linear_combination d * hpp
end SatzI
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
lemma s2_Fe'_eq {B : Type*} [CommRing B] (u : ℕ → ℤ) (M : ℕ) (x : B) : Fe' u M x = Fe u M x := rfl
lemma s2_Lp_sub {B : Type*} [CommRing B] (f g : B[X]) : Lp (f - g) = Lp f - Lp g := by
  unfold Lp
  simp only [derivative_sub, derivative_mul, derivative_X]
  ring
lemma s2_Lq_sub {B : Type*} [CommRing B] (f g : B[X]) : Lq (f - g) = Lq f - Lq g := by
  unfold Lq
  simp only [derivative_sub]
  ring
lemma s2_Lp_mul_gen {B : Type*} [CommRing B] (g h : B[X]) :
    Lp (g * h) = g * Lp h + (X * derivative g) * Lq h
      + (1 - 11 * X - X ^ 2) * (X * derivative (X * derivative g)) * h := by
  unfold Lp Lq
  simp only [derivative_mul, derivative_add, derivative_X, one_mul]
  ring
lemma s2_Lq_mul_gen {B : Type*} [CommRing B] (g h : B[X]) :
    Lq (g * h) = g * Lq h + 2 * (1 - 11 * X - X ^ 2) * (X * derivative g) * h := by
  unfold Lq
  simp only [derivative_mul]
  ring
lemma s2_Lp_mul {B : Type*} [CommRing B] (g f : B[X]) (hg : derivative g = 0) :
    Lp (g * f) = g * Lp f := by
  rw [s2_Lp_mul_gen, hg, mul_zero, derivative_zero, mul_zero]
  ring
lemma s2_Lt_sub {R : Type*} [CommRing R] (D : R →+ R) (X y m f g : R) :
    Lt D X y m (f - g) = Lt D X y m f - Lt D X y m g := by
  unfold Lt
  simp only [map_sub, mul_sub]
  ring
lemma s2_Lt_2P {A : Type*} [CommRing A] (P : A[X]) (hP2 : P ^ 2 = 0) (y : A) (f : A[X]) :
    Lt (dX A) X (C y) (2 * P) f = ee X (C y) ^ 2 * Lp f
      - 2 * P * C y * X * (ee X (C y) * Lq f + (1 - 11 * X - X ^ 2) * f) := by
  unfold Lt Lp Lq phi
  simp only [dX_apply]
  linear_combination (4 * C y ^ 2 * X ^ 2 * f * (1 - 11 * X - X ^ 2)) * hP2
lemma s2_deg_s {A : Type*} [CommRing A] (y : A) (p : ℕ) : ((X * C y) ^ p : A[X]).natDegree ≤ p := by
  have h : (X * C y : A[X]).natDegree ≤ 1 := by compute_degree
  have h2 := natDegree_pow_le_of_le p h
  rw [mul_one] at h2
  exact h2
lemma s2_deg_one_s {A : Type*} [CommRing A] (y : A) (p : ℕ) :
    (1 + (X * C y) ^ p : A[X]).natDegree ≤ p :=
  (natDegree_add_le _ _).trans (max_le (by rw [natDegree_one]; exact Nat.zero_le _) (s2_deg_s y p))
lemma s2_coeff0_one_s {A : Type*} [CommRing A] (y : A) (p : ℕ) (hp : p ≠ 0) :
    (1 + (X * C y) ^ p : A[X]).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [hp]
lemma s2_coeff_s {A : Type*} [CommRing A] (y : A) (p n : ℕ) (G : A[X]) :
    ((X * C y) ^ p * G).coeff (n + p) = y ^ p * G.coeff n := by
  rw [show (X * C y) ^ p * G = C (y ^ p) * (G * X ^ p) by rw [mul_pow, C_pow]; ring, coeff_C_mul,
    coeff_mul_X_pow]
lemma s2_top_sum {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (y : B) :
    y * ∑ n ∈ Finset.range p, ((u n : ℤ) : B) * (-y) ^ n * y ^ (2 * (p - 1 - n))
      = y ^ p * (Fe u p y - ((p : ℕ) : B) * Te p u y) := by
  have hev := even_pred_of_prime p hp hp2
  have hR : ∑ n ∈ Finset.range p, ((u n : ℤ) : B) * (-y) ^ n * y ^ (2 * (p - 1 - n))
      = ∑ n ∈ Finset.range p, ((u (p - 1 - n) : ℤ) : B) * (-y) ^ (p - 1 - n)
          * y ^ (2 * (p - 1 - (p - 1 - n))) :=
    (Finset.sum_range_reflect (fun n => ((u n : ℤ) : B) * (-y) ^ n * y ^ (2 * (p - 1 - n))) p).symm
  unfold Fe Te
  rw [hR]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hrs := u_reflect_sq (B := B) p hp hpp u hu0 hu1 hur hup1 n hn'
  have hsign : (-1 : B) ^ (p - 1 - n) * (-1) ^ n = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : n ≤ p - 1)]
    exact hev.neg_one_pow
  have hsq : ((-1 : B) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e1 : y ^ p = y ^ (p - 1 - n) * y ^ n * y := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [show p - 1 - (p - 1 - n) = n by omega, e1, neg_pow]
  linear_combination (y ^ (p - 1 - n) * y ^ n * y * y ^ n) * hrs
    - (y ^ (p - 1 - n) * y ^ n * y * y ^ n * ((u (p - 1 - n) : ℤ) : B) * (-1 : B) ^ (p - 1 - n)) * hsq
    + (y ^ (p - 1 - n) * y ^ n * y * y ^ n * ((u (p - 1 - n) : ℤ) : B) * (-1 : B) ^ n) * hsign
lemma s2_uniq {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : ((p : ℕ) : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (G : B[X]) (hdeg : G.natDegree ≤ 2 * p - 1)
    (hL : Lp G = 0) (h0 : G.coeff 0 = 0) (htop : G.coeff (2 * p - 1) = 0) : G = 0 := by
  have hp2 := hp.two_le
  have h := sol_Lp p hp hpB u hu0 hu1 hur G hdeg hL
  rw [h0, C_0, zero_add] at h
  have hc : G.coeff (2 * p - 1) = (C (G.coeff p) * X ^ p * FF u p).coeff (2 * p - 1) :=
    congrArg (fun q : B[X] => q.coeff (2 * p - 1)) h
  rw [htop, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega : p ≤ 2 * p - 1),
    show 2 * p - 1 - p = p - 1 by omega, coeff_FF, if_pos (by omega : p - 1 < p), hup1, mul_one] at hc
  rw [h, ← hc, C_0, zero_mul, zero_mul]
lemma s2_LF {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n) :
    Lp (FF u p : A[X]) = 0 := by
  have hpe : p - 1 + 1 = p := by have := hp.two_le; omega
  have h := Lp_FF (B := A) u hu0 hu1 hur (p - 1)
  rw [hpe] at h
  have h3 : ((p - 1 : ℕ) : A[X]) + 1 = C ((p : ℕ) : A) := by
    rw [← Nat.cast_add_one, hpe, map_natCast]
  rw [h, h3, ← C_pow, hpp, C_0]
  ring
lemma s2_LTF {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    C ((p : ℕ) : A) * (Lp (TT p u : A[X]) + Lq (FF u p : A[X])) = 0 := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hrh⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hrhp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hrh, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_span_singleton_self _
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hrh, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  obtain ⟨Ψ, hPs⟩ : ∃ Ψ : A[X] →+* (A ⧸ I)[X], Ψ = mapRingHom ρ := ⟨_, rfl⟩
  have hPsc : ∀ (f : A[X]) (n : ℕ), (Ψ f).coeff n = ρ (f.coeff n) := by
    intro f n; rw [hPs, coe_mapRingHom, coeff_map]
  have hPsX : Ψ X = X := by rw [hPs, coe_mapRingHom, Polynomial.map_X]
  have hPsC : ∀ a, Ψ (C a) = C (ρ a) := by intro a; rw [hPs, coe_mapRingHom, Polynomial.map_C]
  have hPsder : ∀ f : A[X], Ψ (derivative f) = derivative (Ψ f) := by
    intro f; simp only [hPs, coe_mapRingHom, derivative_map]
  have hPsLp : ∀ f : A[X], Ψ (Lp f) = Lp (Ψ f) := by
    intro f
    unfold Lp
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, hPsX, hPsder]
  have hPsLq : ∀ f : A[X], Ψ (Lq f) = Lq (Ψ f) := by
    intro f
    unfold Lq
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, hPsX, hPsder]
  have hPsTT : Ψ (TT p u) = TT p u := by
    unfold TT
    simp only [map_sum, map_mul, map_pow, hPsC, hPsX, map_intCast]
  have hPsFF : Ψ (FF u p) = FF u p := by
    unfold FF
    simp only [map_sum, map_mul, map_pow, hPsC, hPsX, map_intCast]
  have hB := Lp_TT (B := A ⧸ I) p hp hp2 hrhp u hu0 hu1 hur hup1z
  have h0 : Ψ (Lp (TT p u) + Lq (FF u p)) = 0 := by
    rw [map_add, hPsLp, hPsLq, hPsTT, hPsFF, hB, neg_add_cancel]
  ext n
  rw [coeff_C_mul, coeff_zero]
  have hn := hPsc (Lp (TT p u) + Lq (FF u p)) n
  rw [h0, coeff_zero] at hn
  obtain ⟨b, hb⟩ := hker _ hn.symm
  rw [hb, ← mul_assoc, ← pow_two, hpp, zero_mul]
lemma s2_uniq_sq {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hann : ∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : A) = 1) (y : A) (D : A[X]) (hdeg : D.natDegree ≤ 2 * p - 1)
    (hL : Lt (dX A) X (C y) (2 * C ((p : ℕ) : A)) D = 0)
    (h0 : D.coeff 0 = 0) (htop : D.coeff (2 * p - 1) = 0) : D = 0 := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hrh⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hrhp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hrh, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_span_singleton_self _
  have hin : ∀ b : A, ρ (((p : ℕ) : A) * b) = 0 := by
    intro b
    rw [map_mul, map_natCast, hrhp, zero_mul]
  have hannρ : ∀ a : A, ((p : ℕ) : A) * a = 0 → ρ a = 0 := by
    intro a ha
    obtain ⟨b, hb⟩ := hann a ha
    rw [hb]; exact hin b
  obtain ⟨Ψ, hPs⟩ : ∃ Ψ : A[X] →+* (A ⧸ I)[X], Ψ = mapRingHom ρ := ⟨_, rfl⟩
  have hPsc : ∀ (f : A[X]) (n : ℕ), (Ψ f).coeff n = ρ (f.coeff n) := by
    intro f n; rw [hPs, coe_mapRingHom, coeff_map]
  have hPsd : ∀ f, Ψ (dX A f) = dX (A ⧸ I) (Ψ f) := by
    intro f; simp only [hPs, dX_apply, coe_mapRingHom, derivative_map]
  have hPsX : Ψ X = X := by rw [hPs, coe_mapRingHom, Polynomial.map_X]
  have hPsC : ∀ a, Ψ (C a) = C (ρ a) := by intro a; rw [hPs, coe_mapRingHom, Polynomial.map_C]
  have hupB : ((u (p - 1) : ℤ) : A ⧸ I) = 1 := by rw [← map_intCast ρ, hup1, map_one]
  have hm0 : Ψ (2 * C ((p : ℕ) : A)) = 0 := by
    rw [map_mul, hPsC, map_natCast ρ p, hrhp, C_0, mul_zero]
  have hdiv : ∀ g : A[X], Ψ g = 0 → ∃ g' : A[X], g' * C ((p : ℕ) : A) = g := by
    intro g hg
    have hmem : g ∈ Ideal.map (C : A →+* A[X]) I := by
      rw [Ideal.mem_map_C_iff]
      intro n
      have h := hPsc g n
      rw [hg, coeff_zero] at h
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hrh]
      exact h.symm
    rw [hI, Ideal.map_span, Set.image_singleton] at hmem
    exact Ideal.mem_span_singleton'.mp hmem
  have key : ∀ g : A[X], Ψ (Lt (dX A) X (C y) (2 * C ((p : ℕ) : A)) g) = 0 →
      (Ψ g).natDegree ≤ 2 * p - 1 → ρ (g.coeff 0) = 0 → ρ (g.coeff (2 * p - 1)) = 0 → Ψ g = 0 := by
    intro g hg hd hg0 hgt
    rw [Lt_map Ψ hPsd, hPsX, hPsC, hm0, Lt_zero_eq, pow_two, mul_assoc] at hg
    have hLg := ee_cancel (ρ y) _ (ee_cancel (ρ y) _ hg)
    refine s2_uniq p hp hrhp u hu0 hu1 hur hupB (Ψ g) hd hLg ?_ ?_
    · rw [hPsc]; exact hg0
    · rw [hPsc]; exact hgt
  have hPsD : Ψ D = 0 := by
    refine key D (by rw [hL, map_zero]) ?_ (by rw [h0, map_zero]) (by rw [htop, map_zero])
    rw [hPs, coe_mapRingHom]
    exact natDegree_map_le.trans hdeg
  obtain ⟨n₁, hn₁⟩ := hdiv D hPsD
  have hcoef : ∀ m, D.coeff m = ((p : ℕ) : A) * n₁.coeff m := by
    intro m; rw [← hn₁, coeff_mul_C, mul_comm]
  have hLt1 : Ψ (Lt (dX A) X (C y) (2 * C ((p : ℕ) : A)) n₁) = 0 := by
    have hz : (((p : ℕ) : ℤ) : A[X]) * Lt (dX A) X (C y) (2 * C ((p : ℕ) : A)) n₁ = 0 := by
      rw [← Lt_int_mul (isDer_dX A)]
      have e : (((p : ℕ) : ℤ) : A[X]) * n₁ = D := by
        rw [← hn₁, Int.cast_natCast, ← map_natCast (C : A →+* A[X]) p, mul_comm]
      rw [e]; exact hL
    ext m
    rw [hPsc, coeff_zero]
    apply hannρ
    have h := congrArg (fun q : A[X] => q.coeff m) hz
    simp only [Int.cast_natCast, coeff_natCast_mul, coeff_zero] at h
    exact h
  have hd1 : (Ψ n₁).natDegree ≤ 2 * p - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hPsc]
    apply hannρ
    rw [← hcoef]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm)
  have hPs1 : Ψ n₁ = 0 :=
    key n₁ hLt1 hd1 (hannρ _ (by rw [← hcoef, h0])) (hannρ _ (by rw [← hcoef, htop]))
  obtain ⟨n₂, hn₂⟩ := hdiv n₁ hPs1
  rw [← hn₁, ← hn₂, mul_assoc, ← C_mul, ← pow_two, hpp, C_0, mul_zero]
set_option maxHeartbeats 8000000 in
lemma s2_LtZ {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (y : A) :
    Lt (dX A) X (C y) (2 * C ((p : ℕ) : A))
      ((2 * ee X (C y) ^ p - 1 - (X * C y) ^ p) * FF u p * C (Fe u p y)
        - C ((p : ℕ) : A) * (X * C y) ^ p * (TT p u * C (Fe u p y) + FF u p * C (Te p u y))) = 0 := by
  have hp2 := hp.two_le
  have hp2' : p ≠ 2 := by omega
  have hp1 : 1 ≤ p := by omega
  have hpe : p - 1 + 1 = p := by omega
  have hLT0 := s2_LTF p hp hp2' hpp u hu0 hu1 hur hup1z
  have hLF := s2_LF p hp hpp u hu0 hu1 hur
  obtain ⟨P, hP⟩ : ∃ P : A[X], P = C ((p : ℕ) : A) := ⟨_, rfl⟩
  rw [← hP] at hLT0 ⊢
  have hP2 : P ^ 2 = 0 := by rw [hP, ← C_pow, hpp, C_0]
  have hdP : derivative P = 0 := by rw [hP, derivative_C]
  have hc1 : C (((p - 1 : ℕ) : A)) = P - 1 := by
    rw [hP, Nat.cast_sub hp1, Nat.cast_one, map_sub, map_one]
  have hde : derivative (ee X (C y)) = C y := by
    unfold ee
    rw [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X]
    ring
  have hdw : derivative (X * C y : A[X]) = C y := by
    rw [derivative_mul, derivative_C, derivative_X]
    ring
  have hdE : derivative (ee X (C y) ^ p) = P * C y * ee X (C y) ^ (p - 1) := by
    rw [derivative_pow, hde, hP]; ring
  have hdE1 : derivative (ee X (C y) ^ (p - 1)) = (P - 1) * C y * ee X (C y) ^ (p - 1 - 1) := by
    rw [derivative_pow, hde, hc1]; ring
  have hds : derivative ((X * C y) ^ p) = P * C y * (X * C y) ^ (p - 1) := by
    rw [derivative_pow, hdw, hP]; ring
  have hdt : derivative ((X * C y) ^ (p - 1)) = (P - 1) * C y * (X * C y) ^ (p - 1 - 1) := by
    rw [derivative_pow, hdw, hc1]; ring
  have hE1 : ee X (C y) ^ p = ee X (C y) ^ (p - 1) * ee X (C y) := by rw [← pow_succ, hpe]
  have he12 : ee X (C y) ^ (p - 1) = ee X (C y) ^ (p - 1 - 1) * ee X (C y) := by
    rw [← pow_succ, show p - 1 - 1 + 1 = p - 1 by omega]
  have hst : (X * C y) ^ p = (X * C y) ^ (p - 1) * (X * C y) := by rw [← pow_succ, hpe]
  have htt : (X * C y) ^ (p - 1) = (X * C y) ^ (p - 1 - 1) * (X * C y) := by
    rw [← pow_succ, show p - 1 - 1 + 1 = p - 1 by omega]
  obtain ⟨r0, hr⟩ := exists_add_pow_prime_eq hp (1 : A[X]) (C y * X)
  have hpc : ((p : ℕ) : A[X]) = P := by rw [hP, map_natCast (C : A →+* A[X]) p]
  obtain ⟨r, hbin⟩ : ∃ r : A[X], ee X (C y) ^ p = 1 + (X * C y) ^ p + P * r := by
    refine ⟨C y * X * r0, ?_⟩
    unfold ee
    rw [hr, one_pow, mul_comm X (C y), ← hpc]
    ring
  obtain ⟨G₁, hG₁⟩ : ∃ G : A[X], G = C (Fe u p y) * (ee X (C y) ^ p + ee X (C y) ^ p - 1 - (X * C y) ^ p)
      - C (Te p u y) * P * (X * C y) ^ p := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : A[X], g = C (Fe u p y) * P * (X * C y) ^ p := ⟨_, rfl⟩
  have hZ' : (2 * ee X (C y) ^ p - 1 - (X * C y) ^ p) * FF u p * C (Fe u p y)
        - P * (X * C y) ^ p * (TT p u * C (Fe u p y) + FF u p * C (Te p u y))
      = G₁ * FF u p - g₂ * TT p u := by
    rw [hG₁, hg₂]; ring
  rw [hZ', s2_Lt_2P P hP2 y, s2_Lp_sub, s2_Lp_mul_gen, s2_Lp_mul_gen, s2_Lq_sub, s2_Lq_mul_gen,
    s2_Lq_mul_gen, hLF, hG₁, hg₂]
  simp only [derivative_mul, derivative_sub, derivative_add, derivative_C, derivative_X, derivative_one,
    derivative_zero, hdE, hds, hdE1, hdt, hdP, zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  generalize ee X (C y) ^ p = E at hE1 hbin ⊢
  generalize ee X (C y) ^ (p - 1) = e1 at hE1 he12 ⊢
  generalize ee X (C y) ^ (p - 1 - 1) = e2 at he12 ⊢
  generalize (X * C y) ^ p = s at hst hbin ⊢
  generalize (X * C y) ^ (p - 1) = t at hst htt ⊢
  generalize (X * C y) ^ (p - 1 - 1) = t2 at htt ⊢
  have hbin3 : e2 * ee X (C y) ^ 2 = 1 + t2 * (X * C y) ^ 2 + P * r := by
    linear_combination (-(ee X (C y))) * he12 - hE1 + hbin + hst + (X * C y) * htt
  unfold ee at hE1 he12 hbin3 ⊢
  generalize C y = Y at hE1 he12 hbin3 hst htt ⊢
  generalize Lq (FF u p : A[X]) = QF at hLT0 ⊢
  generalize Lp (TT p u : A[X]) = LT at hLT0 ⊢
  generalize Lq (TT p u : A[X]) = QT
  generalize (FF u p : A[X]) = F
  generalize (TT p u : A[X]) = T
  generalize C (Fe u p y) = c
  generalize C (Te p u y) = d
  linear_combination (-c*s*(X*Y + 1)^2) * hLT0
      + (4*P*X*Y*c*(F*X^2 + 11*F*X - F - QF*X*Y - QF)) * hE1
      + (2*P*X*Y*c*(X*Y + 1)*(4*F*P*X^3*Y + 44*F*P*X^2*Y - 4*F*P*X*Y - F*X^3*Y - 11*F*X^2*Y + F*X^2 + F*X*Y + 11*F*X - F - QF*X*Y - QF)) * he12
      + (-P*(2*F*P*X^3*Y*d + 22*F*P*X^2*Y*d - 2*F*P*X*Y*d + 2*F*X^3*Y*c + 22*F*X^2*Y*c - 2*F*X*Y*c - 2*P*QF*X^2*Y^2*d - 2*P*QF*X*Y*d - 2*P*QT*X^2*Y^2*c - 2*P*QT*X*Y*c + 2*P*T*X^3*Y*c + 22*P*T*X^2*Y*c - 2*P*T*X*Y*c - 3*QF*X^2*Y^2*c - 4*QF*X*Y*c - QF*c)) * hst
      + (-P*X*Y*(4*F*P^2*X^4*Y^2*d + 44*F*P^2*X^3*Y^2*d + 4*F*P^2*X^3*Y*d - 4*F*P^2*X^2*Y^2*d + 44*F*P^2*X^2*Y*d - 4*F*P^2*X*Y*d + 4*F*P*X^4*Y^2*c - F*P*X^4*Y^2*d + 44*F*P*X^3*Y^2*c - 11*F*P*X^3*Y^2*d + 4*F*P*X^3*Y*c - 4*F*P*X^2*Y^2*c + F*P*X^2*Y^2*d + 44*F*P*X^2*Y*c - F*P*X^2*d - 4*F*P*X*Y*c - 11*F*P*X*d + F*P*d - F*X^4*Y^2*c - 11*F*X^3*Y^2*c + F*X^2*Y^2*c - F*X^2*c - 11*F*X*c + F*c + 4*P^2*T*X^4*Y^2*c + 44*P^2*T*X^3*Y^2*c + 4*P^2*T*X^3*Y*c - 4*P^2*T*X^2*Y^2*c + 44*P^2*T*X^2*Y*c - 4*P^2*T*X*Y*c - P*QF*X^2*Y^2*d + P*QF*d - P*QT*X^2*Y^2*c + P*QT*c - P*T*X^4*Y^2*c - 11*P*T*X^3*Y^2*c + P*T*X^2*Y^2*c - P*T*X^2*c - 11*P*T*X*c + P*T*c - 2*QF*X^2*Y^2*c - 2*QF*X*Y*c)) * htt
      + (2*P*X*Y*c*(F*X^2 + 11*F*X - F - QF*X*Y - QF)) * hbin3
      + (X*Y*(-3*F*P*X^5*Y^3*d*t2 - 33*F*P*X^4*Y^3*d*t2 - 2*F*P*X^4*Y^2*d*t2 + 3*F*P*X^3*Y^3*d*t2 - 22*F*P*X^3*Y^2*d*t2 + F*P*X^3*Y*d*t2 + 2*F*P*X^2*Y^2*d*t2 + 11*F*P*X^2*Y*d*t2 - F*P*X*Y*d*t2 + 6*F*X^5*Y^3*c*e2 - 3*F*X^5*Y^3*c*t2 + 66*F*X^4*Y^3*c*e2 - 33*F*X^4*Y^3*c*t2 + 12*F*X^4*Y^2*c*e2 - 2*F*X^4*Y^2*c*t2 - 2*F*X^4*Y^2*d*t2 - 6*F*X^3*Y^3*c*e2 + 3*F*X^3*Y^3*c*t2 + 132*F*X^3*Y^2*c*e2 - 22*F*X^3*Y^2*c*t2 - 22*F*X^3*Y^2*d*t2 + 6*F*X^3*Y*c*e2 + F*X^3*Y*c*t2 - 12*F*X^2*Y^2*c*e2 + 2*F*X^2*Y^2*c*t2 + 2*F*X^2*Y^2*d*t2 + 66*F*X^2*Y*c*e2 + 11*F*X^2*Y*c*t2 + 2*F*X^2*c*r - 6*F*X*Y*c*e2 - F*X*Y*c*t2 + 22*F*X*c*r - 2*F*c*r - 3*P*T*X^5*Y^3*c*t2 - 33*P*T*X^4*Y^3*c*t2 - 2*P*T*X^4*Y^2*c*t2 + 3*P*T*X^3*Y^3*c*t2 - 22*P*T*X^3*Y^2*c*t2 + P*T*X^3*Y*c*t2 + 2*P*T*X^2*Y^2*c*t2 + 11*P*T*X^2*Y*c*t2 - P*T*X*Y*c*t2 + QF*X^3*Y^3*d*t2 - 2*QF*X*Y*c*r - QF*X*Y*d*t2 - 2*QF*c*r + QT*X^3*Y^3*c*t2 - QT*X*Y*c*t2 - 2*T*X^4*Y^2*c*t2 - 22*T*X^3*Y^2*c*t2 + 2*T*X^2*Y^2*c*t2)) * hP2
theorem satz2_modp {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpB : ((p : ℕ) : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (y : B) :
    ee X (C y) * NN u (X : B[X]) (C y) p = (1 + (X * C y) ^ p) * FF u p * C (Fe u p y) := by
  have hp2 := hp.two_le
  have hp2' : p ≠ 2 := by omega
  have hpe : p - 1 + 1 = p := by omega
  have hpX : ((p : ℕ) : B[X]) = 0 := by rw [← map_natCast (C : B →+* B[X]) p, hpB, C_0]
  have hpp : ((p : ℕ) : B) ^ 2 = 0 := by rw [hpB]; ring
  obtain ⟨N, hN⟩ : ∃ N : B[X], N = NN u (X : B[X]) (C y) p := ⟨_, rfl⟩
  rw [← hN]
  have hNdeg : N.natDegree ≤ 2 * (p - 1) := by rw [hN]; exact NN_deg u y p
  have hLt : Lt (dX B) X (C y) (-1) N = 0 := by
    have h := Lt_NN_poly y u hu0 hu1 hur (p - 1)
    rw [hpe] at h
    have h3 : ((p - 1 : ℕ) : B[X]) + 1 = 0 := by rw [← Nat.cast_add_one, hpe, hpX]
    have h4 : (-1 : B[X]) = 2 * ((p - 1 : ℕ) : B[X]) + 1 := by linear_combination (-2 : B[X]) * h3
    rw [hN, h4, h, h3]
    ring
  have hL1 : Lp (ee X (C y) * N) = 0 := Lt_neg_one y N hLt
  have hLF : Lp (FF u p : B[X]) = 0 := s2_LF p hp hpp u hu0 hu1 hur
  have hdg : derivative ((1 + (X * C y) ^ p) * C (Fe u p y) : B[X]) = 0 := by
    have hdXp : derivative (X ^ p : B[X]) = 0 := by rw [derivative_X_pow, hpB, C_0, zero_mul]
    simp only [mul_pow, ← C_pow, derivative_mul, derivative_add, derivative_one, hdXp, derivative_C,
      zero_mul, mul_zero, add_zero, zero_add] <;> ring
  have hR : Lp ((1 + (X * C y) ^ p) * FF u p * C (Fe u p y)) = 0 := by
    rw [show (1 + (X * C y) ^ p) * FF u p * C (Fe u p y)
        = ((1 + (X * C y) ^ p) * C (Fe u p y)) * FF u p by ring, s2_Lp_mul _ _ hdg, hLF, mul_zero]
  have hFdeg : (FF u p : B[X]).natDegree ≤ p - 1 := by unfold FF; exact aw_natDegree_sumC _ _
  apply sub_eq_zero.mp
  apply s2_uniq p hp hpB u hu0 hu1 hur hup1
  · have h1 : (ee X (C y) * N).natDegree ≤ 2 * p - 1 :=
      (natDegree_mul_le_of_le (ee_deg y) hNdeg).trans (by omega)
    have h2 : ((1 + (X * C y) ^ p) * FF u p * C (Fe u p y) : B[X]).natDegree ≤ 2 * p - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (s2_deg_one_s y p) hFdeg)
        (natDegree_C _).le).trans (by omega)
    exact (natDegree_sub_le _ _).trans (max_le h1 h2)
  · rw [s2_Lp_sub, hL1, hR, sub_zero]
  · rw [coeff_sub, ee_mul_coeff_zero, hN, NN_coeff_zero, mul_coeff_zero, mul_coeff_zero, coeff_C_zero,
      s2_coeff0_one_s y p hp.ne_zero, coeff_FF, if_pos hp.pos, hu0, Int.cast_one, s2_Fe'_eq]
    ring
  · rw [coeff_sub, sub_eq_zero]
    have hl : (ee X (C y) * N).coeff (2 * p - 1) = y ^ p * Fe u p y := by
      rw [show 2 * p - 1 = 2 * (p - 1) + 1 by omega, ee_mul_coeff_succ,
        coeff_eq_zero_of_natDegree_lt (show N.natDegree < 2 * (p - 1) + 1 by omega), zero_add, hN,
        NN_coeff_top, s2_top_sum p hp hp2' hpp u hu0 hu1 hur hup1 y, hpB, zero_mul, sub_zero]
    have hr : ((1 + (X * C y) ^ p) * FF u p * C (Fe u p y)).coeff (2 * p - 1) = y ^ p * Fe u p y := by
      rw [coeff_mul_C, show (1 + (X * C y) ^ p) * FF u p = FF u p + (X * C y) ^ p * FF u p by ring,
        coeff_add, show 2 * p - 1 = (p - 1) + p by omega, s2_coeff_s]
      simp only [coeff_FF, if_neg (show ¬ (p - 1 + p < p) by omega), if_pos (show p - 1 < p by omega), hup1]
      ring
    rw [hl, hr]
theorem satz2 {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hann : ∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (y : A) :
    ee X (C y) * NN u (X : A[X]) (C y) p
      = (2 * ee X (C y) ^ p - 1 - (X * C y) ^ p) * FF u p * C (Fe u p y)
        - C ((p : ℕ) : A) * (X * C y) ^ p * (TT p u * C (Fe u p y) + FF u p * C (Te p u y)) := by
  have hp2 := hp.two_le
  have hp2' : p ≠ 2 := by omega
  have hpe : p - 1 + 1 = p := by omega
  have hup1 : ((u (p - 1) : ℤ) : A) = 1 := aw_cast_one p hpp _ hup1z
  have hLZ := s2_LtZ p hp hp5 hpp u hu0 hu1 hur hup1z y
  obtain ⟨N, hN⟩ : ∃ N : A[X], N = NN u (X : A[X]) (C y) p := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : A[X], Z = (2 * ee X (C y) ^ p - 1 - (X * C y) ^ p) * FF u p * C (Fe u p y)
        - C ((p : ℕ) : A) * (X * C y) ^ p * (TT p u * C (Fe u p y) + FF u p * C (Te p u y)) :=
    ⟨_, rfl⟩
  rw [← hN, ← hZ]
  rw [← hZ] at hLZ
  have hNdeg : N.natDegree ≤ 2 * (p - 1) := by rw [hN]; exact NN_deg u y p
  have hFdeg : (FF u p : A[X]).natDegree ≤ p - 1 := by unfold FF; exact aw_natDegree_sumC _ _
  have hTdeg : (TT p u : A[X]).natDegree ≤ p - 1 := by unfold TT; exact aw_natDegree_sumC _ _
  have hEdeg : (ee X (C y) ^ p).natDegree ≤ p := by
    have h := natDegree_pow_le_of_le p (ee_deg y)
    rw [mul_one] at h
    exact h
  have h3 : ((p - 1 : ℕ) : A[X]) + 1 = C ((p : ℕ) : A) := by
    rw [← Nat.cast_add_one, hpe, map_natCast]
  have hLN : Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) N = 0 := by
    have h := Lt_NN_poly y u hu0 hu1 hur (p - 1)
    rw [hpe] at h
    rw [hN, h, h3, ← C_pow, hpp, C_0]
    ring
  have hLeN : Lt (dX A) X (C y) (2 * C ((p : ℕ) : A)) (ee X (C y) * N) = 0 := by
    rw [show (2 : A[X]) * C ((p : ℕ) : A) = (2 * ((p - 1 : ℕ) : A[X]) + 1) + 1 by rw [← h3]; ring,
      Lt_mul_ee (isDer_dX A) X (C y) (by simp [dX_apply]) (by simp [dX_apply]), hLN, mul_zero]
  apply sub_eq_zero.mp
  refine s2_uniq_sq p hp hpp hann u hu0 hu1 hur hup1 y _ ?_ ?_ ?_ ?_
  · have h1 : (ee X (C y) * N).natDegree ≤ 2 * p - 1 :=
      (natDegree_mul_le_of_le (ee_deg y) hNdeg).trans (by omega)
    have hs := s2_deg_s y p
    have h2d : (2 : A[X]).natDegree ≤ 0 := le_of_eq (natDegree_ofNat (R := A) 2)
    have h2c : (2 * ee X (C y) ^ p - 1 - (X * C y) ^ p : A[X]).natDegree ≤ p := by
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) hs)
      · exact (natDegree_mul_le_of_le h2d hEdeg).trans (by omega)
      · rw [natDegree_one]; exact Nat.zero_le _
    have h2 : Z.natDegree ≤ 2 * p - 1 := by
      rw [hZ]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h2c hFdeg) (natDegree_C _).le).trans
          (by omega)
      · have hin : (TT p u * C (Fe u p y) + FF u p * C (Te p u y) : A[X]).natDegree ≤ p - 1 :=
          (natDegree_add_le _ _).trans (max_le
            ((natDegree_mul_le_of_le hTdeg (natDegree_C _).le).trans (by omega))
            ((natDegree_mul_le_of_le hFdeg (natDegree_C _).le).trans (by omega)))
        exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C _).le hs) hin).trans
          (by omega)
    exact (natDegree_sub_le _ _).trans (max_le h1 h2)
  · rw [s2_Lt_sub, hLeN, hLZ, sub_zero]
  · have hZ0 : Z.coeff 0 = Fe u p y := by
      rw [coeff_zero_eq_eval_zero, hZ]
      have hF0 : eval 0 (FF u p : A[X]) = 1 := by
        rw [← coeff_zero_eq_eval_zero, coeff_FF, if_pos hp.pos, hu0, Int.cast_one]
      simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, hF0, ee,
        zero_mul, mul_zero, add_zero, zero_pow hp.ne_zero, one_pow, sub_zero] <;> ring
    rw [coeff_sub, ee_mul_coeff_zero, hN, NN_coeff_zero, hZ0, s2_Fe'_eq, sub_self]
  · have hl : (ee X (C y) * N).coeff (2 * p - 1) = y ^ p * (Fe u p y - ((p : ℕ) : A) * Te p u y) := by
      rw [show 2 * p - 1 = 2 * (p - 1) + 1 by omega, ee_mul_coeff_succ,
        coeff_eq_zero_of_natDegree_lt (show N.natDegree < 2 * (p - 1) + 1 by omega), zero_add, hN,
        NN_coeff_top, s2_top_sum p hp hp2' hpp u hu0 hu1 hur hup1 y]
    have hEp : (ee X (C y) ^ p).coeff p = y ^ p := by
      have h := coeff_pow_of_natDegree_le (m := p) (ee_deg y)
      rw [mul_one, ee_coeff_one] at h
      exact h
    have hFE : (FF u p * ee X (C y) ^ p).coeff (p - 1 + p) = y ^ p := by
      rw [coeff_mul_add_eq_of_natDegree_le hFdeg hEdeg, hEp, coeff_FF, if_pos (by omega : p - 1 < p),
        hup1, one_mul]
    have hθ : ((p : ℕ) : A) * ((thz p u (p - 1) : ℤ) : A) = 0 := by
      obtain ⟨k, hk⟩ := thz_pred p hp hp2' u hu0 hu1 hur hup1z
      rw [hk, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : A) * hpp
    have hr : Z.coeff (2 * p - 1) = y ^ p * (Fe u p y - ((p : ℕ) : A) * Te p u y) := by
      have e1 : Z = C (Fe u p y) * (FF u p * ee X (C y) ^ p + FF u p * ee X (C y) ^ p - FF u p
            - (X * C y) ^ p * FF u p)
          - C ((p : ℕ) : A) * (C (Fe u p y) * ((X * C y) ^ p * TT p u)
            + C (Te p u y) * ((X * C y) ^ p * FF u p)) := by
        rw [hZ]; ring
      rw [e1, show 2 * p - 1 = p - 1 + p by omega]
      simp only [coeff_sub, coeff_add, coeff_C_mul]
      rw [hFE, s2_coeff_s, s2_coeff_s]
      simp only [coeff_FF, aw_coeff_TT, if_pos (show p - 1 < p by omega),
        if_neg (show ¬ (p - 1 + p < p) by omega), hup1]
      linear_combination (-(Fe u p y * y ^ p)) * hθ
    rw [coeff_sub, hl, hr, sub_self]
theorem cusp_sq {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpB : ((p : ℕ) : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (z : B) (hz : 1 - 11 * z - z ^ 2 = 0) :
    Fe u p z ^ 2 * (1 + z ^ 2) ^ p = (1 + z ^ 2) ^ (2 * p - 1) := by
  have hp2 := hp.two_le
  have h := congrArg (eval z) (satz2_modp p hp hp5 hpB u hu0 hu1 hur hup1 z)
  have hN : eval z (NN u (X : B[X]) (C z) p) = (1 + z ^ 2) ^ (2 * (p - 1)) := by
    have h1 := NN_map (evalRingHom z) u (X : B[X]) (C z) p
    simp only [coe_evalRingHom, eval_X, eval_C] at h1
    rw [h1]
    have hb : bh z z = 0 := by
      unfold bh
      linear_combination (2 * z) * hz
    have hc : ch z z = 0 := by
      unfold ch phi
      rw [hz] <;> ring
    unfold NN
    rw [Finset.sum_eq_single 0]
    · rw [hb, hc, Tc_zero, hu0, Int.cast_one, Nat.sub_zero, one_mul, one_mul]
      unfold ee
      rw [← pow_two z]
    · intro n _ hn0
      rw [hb, hc, Tc_zero_right, zero_pow hn0]
      ring
    · intro h0
      exact absurd (Finset.mem_range.mpr hp.pos) h0
  simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_C, eval_FF, ee] at h
  rw [hN, ← pow_two z] at h
  have hap := add_pow_p p hp hpB 1 (z ^ 2)
  rw [one_pow] at hap
  have e2 : (1 + z ^ 2) ^ (2 * p - 1) = (1 + z ^ 2) * (1 + z ^ 2) ^ (2 * (p - 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e2]
  linear_combination (-1 : B) * h + (Fe u p z) ^ 2 * hap
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
lemma au_ne (p : ℕ) (hp : p.Prime) (n : ℕ) (hn0 : 0 < n) (hn : n < p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hn0 h
  omega
lemma au_hK (p : ℕ) (u : ℕ → ℤ) (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    ((u (p - 1) : ℤ) : ZMod p) = 1 := by
  have h := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) hup1z
  rwa [map_intCast, map_one] at h
lemma au_alg_p (p : ℕ) {B : Type*} [CommRing B] [Algebra (ZMod p) B] : ((p : ℕ) : B) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) B), ZMod.natCast_self, map_zero]
lemma au_alg_u (p : ℕ) {B : Type*} [CommRing B] [Algebra (ZMod p) B] (u : ℕ → ℤ)
    (hK : ((u (p - 1) : ℤ) : ZMod p) = 1) : ((u (p - 1) : ℤ) : B) = 1 := by
  rw [← map_intCast (algebraMap (ZMod p) B), hK, map_one]
lemma au_cop_of_unit {K : Type*} [CommRing K] (g f : K[X]) (h : IsUnit (AdjoinRoot.mk g f)) :
    IsCoprime f g := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [← map_mul, ← map_one (AdjoinRoot.mk g), AdjoinRoot.mk_eq_mk] at hv
  obtain ⟨r, hr⟩ := hv
  exact ⟨q, -r, by linear_combination hr⟩
lemma au_unit_f {E : Type*} [CommRing E] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpE : ((p : ℕ) : E) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : E) = 1) (k ip i125 : E) (hip : ip * (1 + k) = 1)
    (h125 : 125 * i125 = 1) (hc : (1 + k - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 2 = 0) :
    IsUnit ((1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip)) := by
  have hz : 1 - 11 * Xi k ip - Xi k ip ^ 2 = 0 := by
    unfold Xi
    linear_combination ip ^ 4 * hc + (ip * k + ip + 1) *
      (11 * ip ^ 2 * k ^ 3 - 23 * ip ^ 2 * k ^ 2 + 9 * ip ^ 2 * k - ip ^ 2 - 1) * hip
  have hcs := cusp_sq p hp hp5 hpE u hu0 hu1 hur hup1 (Xi k ip) hz
  generalize Xi k ip = z at hz hcs ⊢
  have hw : (1 + z ^ 2) * ((123 + 11 * z) * i125) = 1 := by
    linear_combination i125 * (-11 * z - 2) * hz + h125
  have hwu : IsUnit (1 + z ^ 2) := IsUnit.of_mul_eq_one _ hw
  have hFu : IsUnit (Fe u p z) := by
    have h1 : IsUnit (Fe u p z ^ 2 * (1 + z ^ 2) ^ p) := by rw [hcs]; exact hwu.pow _
    rw [pow_two, mul_assoc] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hku : IsUnit (1 + k) := IsUnit.of_mul_eq_one ip (by rw [mul_comm]; exact hip)
  exact (hku.pow _).mul hFu
lemma au_cop_L (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hK : ((u (p - 1) : ℤ) : ZMod p) = 1) :
    IsCoprime (Pl2 (ZMod p) u p) (elL (ZMod p)) := by
  haveI := Fact.mk hp
  apply au_cop_of_unit
  obtain ⟨k, hk⟩ : ∃ k : AdjoinRoot (elL (ZMod p)), k = AdjoinRoot.root (elL (ZMod p)) :=
    ⟨_, rfl⟩
  have hL0 : 1 - 4 * k - k ^ 2 = 0 := by
    have h : AdjoinRoot.mk (elL (ZMod p)) (1 - 4 * X - X ^ 2) = 0 := AdjoinRoot.mk_self
    rw [hk]
    simpa only [map_sub, map_one, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X] using h
  have h2K : (2 : ZMod p) ≠ 0 := by exact_mod_cast au_ne p hp 2 (by norm_num) (by omega)
  have h4K : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2K h2K
  have h5K : (5 : ZMod p) ≠ 0 := by exact_mod_cast au_ne p hp 5 (by norm_num) hp5
  have h125K : (125 : ZMod p) ≠ 0 := by
    rw [show (125 : ZMod p) = 5 ^ 3 by norm_num]; exact pow_ne_zero _ h5K
  have e4 : algebraMap (ZMod p) (AdjoinRoot (elL (ZMod p))) 4 = 4 := map_ofNat _ 4
  have e125 : algebraMap (ZMod p) (AdjoinRoot (elL (ZMod p))) 125 = 125 := map_ofNat _ 125
  have hu4 : (4 : AdjoinRoot (elL (ZMod p))) * algebraMap (ZMod p) _ (4 : ZMod p)⁻¹ = 1 := by
    have h := congrArg (algebraMap (ZMod p) (AdjoinRoot (elL (ZMod p)))) (mul_inv_cancel₀ h4K)
    rw [map_mul, map_one, e4] at h
    exact h
  have hu125 : (125 : AdjoinRoot (elL (ZMod p))) * algebraMap (ZMod p) _ (125 : ZMod p)⁻¹ = 1 := by
    have h := congrArg (algebraMap (ZMod p) (AdjoinRoot (elL (ZMod p)))) (mul_inv_cancel₀ h125K)
    rw [map_mul, map_one, e125] at h
    exact h
  have hip : (k + 3) * algebraMap (ZMod p) _ (4 : ZMod p)⁻¹ * (1 + k) = 1 := by
    linear_combination hu4 - algebraMap (ZMod p) (AdjoinRoot (elL (ZMod p))) (4 : ZMod p)⁻¹ * hL0
  rw [Pl2_hom (AdjoinRoot.mk (elL (ZMod p))) k _ (by rw [hk, AdjoinRoot.mk_X]) hip u p]
  exact au_unit_f p hp hp5 (au_alg_p p) u hu0 hu1 hur (au_alg_u p u hK) k _ _ hip hu125
    (by rw [hL0]; ring)
lemma au_cop_M (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hK : ((u (p - 1) : ℤ) : ZMod p) = 1) :
    IsCoprime (Pl2 (ZMod p) u p) (elM (ZMod p)) := by
  haveI := Fact.mk hp
  apply au_cop_of_unit
  obtain ⟨k, hk⟩ : ∃ k : AdjoinRoot (elM (ZMod p)), k = AdjoinRoot.root (elM (ZMod p)) :=
    ⟨_, rfl⟩
  have hM0 : 1 + k - k ^ 2 = 0 := by
    have h : AdjoinRoot.mk (elM (ZMod p)) (1 + X - X ^ 2) = 0 := AdjoinRoot.mk_self
    rw [hk]
    simpa only [map_sub, map_add, map_one, map_pow, AdjoinRoot.mk_X] using h
  have h5K : (5 : ZMod p) ≠ 0 := by exact_mod_cast au_ne p hp 5 (by norm_num) hp5
  have h125K : (125 : ZMod p) ≠ 0 := by
    rw [show (125 : ZMod p) = 5 ^ 3 by norm_num]; exact pow_ne_zero _ h5K
  have e125 : algebraMap (ZMod p) (AdjoinRoot (elM (ZMod p))) 125 = 125 := map_ofNat _ 125
  have hu125 : (125 : AdjoinRoot (elM (ZMod p))) * algebraMap (ZMod p) _ (125 : ZMod p)⁻¹ = 1 := by
    have h := congrArg (algebraMap (ZMod p) (AdjoinRoot (elM (ZMod p)))) (mul_inv_cancel₀ h125K)
    rw [map_mul, map_one, e125] at h
    exact h
  have hip : (2 - k) * (1 + k) = 1 := by linear_combination hM0
  rw [Pl2_hom (AdjoinRoot.mk (elM (ZMod p))) k _ (by rw [hk, AdjoinRoot.mk_X]) hip u p]
  exact au_unit_f p hp hp5 (au_alg_p p) u hu0 hu1 hur (au_alg_u p u hK) k _ _ hip hu125
    (by rw [hM0]; ring)
lemma au_sep (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    IsCoprime (Pl2 (ZMod p) u p) (derivative (Pl2 (ZMod p) u p)) := by
  have hK := au_hK p u hup1z
  have hw := wr1 p hp hp5 u hu0 hu1 hur hup1z
  have hL := au_cop_L p hp hp5 u hu0 hu1 hur hK
  have hM := au_cop_M p hp hp5 u hu0 hu1 hur hK
  have hg : IsCoprime (Pl2 (ZMod p) u p)
      (elL (ZMod p) * (elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1)) :=
    hL.mul_right ((hM.mul_right hL.pow_right).pow_right)
  obtain ⟨a, b, hab⟩ := hg
  refine ⟨a + b * (X * (1 - X) * (1 + X) * derivative (Ql2 (ZMod p) p u)
      + elL (ZMod p) * Pl2 (ZMod p) u p), -(b * (X * (1 - X) * (1 + X) * Ql2 (ZMod p) p u)), ?_⟩
  linear_combination hab + b * hw
lemma au_f0 (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) :
    eval 0 (Pl2 (ZMod p) u p) = 1 := by
  unfold Pl2
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp [hu0]
  · intro n _ hn
    simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h
lemma au_f1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) :
    eval 1 (Pl2 (ZMod p) u p) ≠ 0 := by
  haveI := Fact.mk hp
  have h2K : (2 : ZMod p) ≠ 0 := by exact_mod_cast au_ne p hp 2 (by norm_num) (by omega)
  have h2K' : (1 + 1 : ZMod p) ≠ 0 := by rw [one_add_one_eq_two]; exact h2K
  unfold Pl2
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp only [hu0, Int.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero, mul_zero, eval_mul,
      eval_pow, eval_add, eval_sub, eval_one, eval_X]
    exact pow_ne_zero _ h2K'
  · intro n _ hn
    simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h
lemma au_Psp0 (p : ℕ) : eval 0 (Psp p) = 0 := by
  rw [← coeff_zero_eq_eval_zero, Psp, coeff_map]
  have h : (PsZ p).coeff 0 = 0 := by
    unfold PsZ
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have hj1 := (Finset.mem_Ico.mp hj).1
    rw [coeff_C_mul_X_pow, if_neg (show ¬ (0 = j) by omega)]
  rw [h, map_zero]
lemma au_Psm0 (p : ℕ) : eval 0 (Psm p) = 0 := by
  unfold Psm
  rw [eval_comp, eval_neg, eval_X, neg_zero, au_Psp0]
lemma au_Ql2_0 (p : ℕ) (u : ℕ → ℤ) : eval 0 (Ql2 (ZMod p) p u) = 0 := by
  unfold Ql2
  rw [eval_finsetSum]
  apply Finset.sum_eq_zero
  intro n _
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [thz_zero]
  · simp [h.ne']
lemma au_Ql1_0 (p : ℕ) (u : ℕ → ℤ) : eval 0 (Ql1 (ZMod p) p u) = 0 := by
  unfold Ql1
  rw [eval_finsetSum]
  apply Finset.sum_eq_zero
  intro n _
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [thz_zero]
  · simp [h.ne']
lemma au_V0 (p : ℕ) (u : ℕ → ℤ) : eval 0 (Vp p u) = 0 := by
  unfold Vp
  simp [au_Psp0 p, au_Psm0 p, au_Ql2_0 p u, au_Ql1_0 p u]
lemma au_V1 (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) : eval 1 (Vp p u) = 0 := by
  haveI := Fact.mk hp
  have hL : eval 1 (elL (ZMod p)) = -4 := by
    unfold elL; simp only [eval_sub, eval_one, eval_mul, eval_X, eval_pow, eval_ofNat]; ring
  have hM : eval 1 (elM (ZMod p)) = 1 := by
    unfold elM; simp only [eval_sub, eval_add, eval_one, eval_X, eval_pow]; ring
  unfold Vp
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat, hL, hM, sub_self,
    zero_mul, mul_zero, ZMod.pow_card, one_pow]
  ring
lemma au_refl2 {B : Type*} [CommRing B] (p : ℕ) (a : ℕ → ℤ) (s : B) (hs : s * s = 1)
    (ha : ∀ n, n < p → ((a (p - 1 - n) : ℤ) : B) = s * (-1) ^ n * ((a n : ℤ) : B))
    (z w : B) (hzw : z * w = -1) :
    z ^ (3 * (p - 1)) * ∑ n ∈ Finset.range p,
        ((a n : ℤ) : B) * w ^ n * (1 - w) ^ (2 * n) * (1 + w) ^ (2 * (p - 1 - n))
      = s * ∑ n ∈ Finset.range p,
        ((a n : ℤ) : B) * z ^ n * (1 - z) ^ (2 * n) * (1 + z) ^ (2 * (p - 1 - n)) := by
  have hR : ∑ n ∈ Finset.range p,
        ((a n : ℤ) : B) * z ^ n * (1 - z) ^ (2 * n) * (1 + z) ^ (2 * (p - 1 - n))
      = ∑ n ∈ Finset.range p, ((a (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n)
          * (1 - z) ^ (2 * (p - 1 - n)) * (1 + z) ^ (2 * (p - 1 - (p - 1 - n))) :=
    (Finset.sum_range_reflect (fun n => ((a n : ℤ) : B) * z ^ n * (1 - z) ^ (2 * n)
      * (1 + z) ^ (2 * (p - 1 - n))) p).symm
  rw [hR, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [ha n hn', show p - 1 - (p - 1 - n) = n by omega]
  have e : z ^ (3 * (p - 1)) = z ^ n * z ^ (2 * n) * z ^ (2 * (p - 1 - n)) * z ^ (p - 1 - n) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [e]
  generalize p - 1 - n = m
  have h1 : (z * w) ^ n = (-1) ^ n := by rw [hzw]
  have h2 : (z * (1 - w)) ^ (2 * n) = (1 + z) ^ (2 * n) := by
    rw [show z * (1 - w) = 1 + z by linear_combination (-1 : B) * hzw]
  have h3 : (z * (1 + w)) ^ (2 * m) = (1 - z) ^ (2 * m) := by
    rw [show z * (1 + w) = z - 1 by linear_combination hzw, pow_mul, pow_mul]
    congr 1; ring
  rw [mul_pow] at h1 h2 h3
  linear_combination ((a n : ℤ) : B) * z ^ m *
    ((z ^ (2 * n) * (1 - w) ^ (2 * n)) * (z ^ (2 * m) * (1 + w) ^ (2 * m)) * h1
      + (-1) ^ n * (z ^ (2 * m) * (1 + w) ^ (2 * m)) * h2
      + (-1) ^ n * (1 + z) ^ (2 * n) * h3
      - (-1) ^ n * (1 + z) ^ (2 * n) * (1 - z) ^ (2 * m) * hs)
lemma au_refl1 {B : Type*} [CommRing B] (p : ℕ) (a : ℕ → ℤ) (s : B) (hs : s * s = 1)
    (ha : ∀ n, n < p → ((a (p - 1 - n) : ℤ) : B) = s * (-1) ^ n * ((a n : ℤ) : B))
    (z w : B) (hzw : z * w = -1) :
    z ^ (3 * (p - 1)) * ∑ n ∈ Finset.range p,
        ((a n : ℤ) : B) * w ^ (2 * n) * (1 + w) ^ n * (1 - w) ^ (p - 1 - n)
      = s * ∑ n ∈ Finset.range p,
        ((a n : ℤ) : B) * z ^ (2 * n) * (1 + z) ^ n * (1 - z) ^ (p - 1 - n) := by
  have hR : ∑ n ∈ Finset.range p,
        ((a n : ℤ) : B) * z ^ (2 * n) * (1 + z) ^ n * (1 - z) ^ (p - 1 - n)
      = ∑ n ∈ Finset.range p, ((a (p - 1 - n) : ℤ) : B) * z ^ (2 * (p - 1 - n))
          * (1 + z) ^ (p - 1 - n) * (1 - z) ^ (p - 1 - (p - 1 - n)) :=
    (Finset.sum_range_reflect (fun n => ((a n : ℤ) : B) * z ^ (2 * n) * (1 + z) ^ n
      * (1 - z) ^ (p - 1 - n)) p).symm
  rw [hR, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [ha n hn', show p - 1 - (p - 1 - n) = n by omega]
  have e : z ^ (3 * (p - 1)) = z ^ (2 * n) * z ^ n * z ^ (p - 1 - n) * z ^ (2 * (p - 1 - n)) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [e]
  generalize p - 1 - n = m
  have h1 : (z * w) ^ (2 * n) = 1 := by rw [hzw, pow_mul, neg_one_sq, one_pow]
  have h2 : (z * (1 + w)) ^ n = (z - 1) ^ n := by
    rw [show z * (1 + w) = z - 1 by linear_combination hzw]
  have h3 : (z * (1 - w)) ^ m = (1 + z) ^ m := by
    rw [show z * (1 - w) = 1 + z by linear_combination (-1 : B) * hzw]
  have h4 : (-1 : B) ^ n * (1 - z) ^ n = (z - 1) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [mul_pow] at h1 h2 h3
  linear_combination ((a n : ℤ) : B) * z ^ (2 * m) *
    ((z ^ n * (1 + w) ^ n) * (z ^ m * (1 - w) ^ m) * h1
      + (z ^ m * (1 - w) ^ m) * h2 + (z - 1) ^ n * h3 - (1 + z) ^ m * h4
      - (1 + z) ^ m * (-1) ^ n * (1 - z) ^ n * hs)
lemma au_aeval_Psp (p : ℕ) (hp : p.Prime) {B : Type*} [CommRing B] [Algebra (ZMod p) B] (w : B) :
    aeval w (Psp p) = ∑ j ∈ Finset.range (p + 1), ((p.choose j / p : ℕ) : B) * w ^ j := by
  have h1 : aeval w (Psp p) = ∑ j ∈ Finset.Ico 1 p, ((p.choose j / p : ℕ) : B) * w ^ j := by
    unfold Psp PsZ
    rw [Polynomial.map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul,
      map_pow, aeval_C, aeval_X, eq_intCast, map_intCast, Int.cast_natCast, Polynomial.map_natCast,
      map_natCast, Polynomial.map_intCast]
  rw [h1, Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp [Nat.div_eq_of_lt hp.one_lt]
lemma au_aeval_Psm (p : ℕ) {B : Type*} [CommRing B] [Algebra (ZMod p) B] (x : B) :
    aeval x (Psm p) = aeval (-x) (Psp p) := by
  unfold Psm
  rw [aeval_comp]
  simp only [map_neg, aeval_X]
lemma au_Psi_refl (p : ℕ) {B : Type*} [CommRing B] (z w e : B) (h : z * w = e) :
    z ^ p * ∑ j ∈ Finset.range (p + 1), ((p.choose j / p : ℕ) : B) * w ^ j
      = ∑ j ∈ Finset.range (p + 1), ((p.choose j / p : ℕ) : B) * e ^ (p - j) * z ^ j := by
  have hR : ∑ j ∈ Finset.range (p + 1), ((p.choose j / p : ℕ) : B) * e ^ (p - j) * z ^ j
      = ∑ j ∈ Finset.range (p + 1), ((p.choose (p + 1 - 1 - j) / p : ℕ) : B)
          * e ^ (p - (p + 1 - 1 - j)) * z ^ (p + 1 - 1 - j) :=
    (Finset.sum_range_reflect (fun j => ((p.choose j / p : ℕ) : B) * e ^ (p - j) * z ^ j)
      (p + 1)).symm
  rw [hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show p + 1 - 1 - j = p - j by omega, show p - (p - j) = j by omega,
    Nat.choose_symm (by omega : j ≤ p)]
  have e1 : z ^ p = z ^ (p - j) * z ^ j := by rw [← pow_add]; congr 1; omega
  have h1 : (z * w) ^ j = e ^ j := by rw [h]
  rw [mul_pow] at h1
  rw [e1]
  linear_combination ((p.choose j / p : ℕ) : B) * z ^ (p - j) * h1
lemma au_Pp_refl (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {B : Type*} [CommRing B]
    [Algebra (ZMod p) B] (z w : B) (hzw : z * w = -1) :
    z ^ p * aeval w (Psp p) = -aeval z (Psm p) := by
  rw [au_aeval_Psm, au_aeval_Psp p hp, au_aeval_Psp p hp, au_Psi_refl p z w (-1) hzw,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hAB : (-1 : B) ^ (p - j) * (-1) ^ j = -1 := by
    rw [← pow_add, show p - j + j = p by omega, hodd.neg_one_pow]
  have hB : ((-1 : B) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [neg_pow z j]
  linear_combination ((p.choose j / p : ℕ) : B) * z ^ j *
    ((-1) ^ j * hAB - (-1) ^ (p - j) * hB)
lemma au_Pm_refl (p : ℕ) (hp : p.Prime) {B : Type*} [CommRing B]
    [Algebra (ZMod p) B] (z w : B) (hzw : z * w = -1) :
    z ^ p * aeval w (Psm p) = aeval z (Psp p) := by
  rw [au_aeval_Psm, au_aeval_Psp p hp, au_aeval_Psp p hp,
    au_Psi_refl p z (-w) 1 (by linear_combination (-1 : B) * hzw)]
  simp only [one_pow, mul_one]
lemma au_rf (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hK : ((u (p - 1) : ℤ) : ZMod p) = 1) {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    (z w : B) (hzw : z * w = -1) :
    z ^ (3 * (p - 1)) * aeval w (Pl2 (ZMod p) u p) = aeval z (Pl2 (ZMod p) u p) := by
  have hpB := au_alg_p p (B := B)
  have hup1B := au_alg_u p u hK (B := B)
  have h := au_refl2 p u (1 : B) (one_mul 1)
    (fun n hn => by rw [u_reflect p hp hpB u hu0 hu1 hur n hn, hup1B]; ring) z w hzw
  unfold Pl2
  simp only [map_sum, map_mul, map_pow, map_sub, map_add, map_one, aeval_X, map_intCast]
  linear_combination h
lemma au_thz_refl (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    (n : ℕ) (hn : n < p) :
    ((thz p u (p - 1 - n) : ℤ) : B) = (-1) * (-1) ^ n * ((thz p u n : ℤ) : B) := by
  have hpB := au_alg_p p (B := B)
  have h := aw_cast_zero (B := B) p hpB _ (thz_reflect p hp hp2 u hu0 hu1 hur hup1z n hn)
  push_cast at h
  have hsq : ((-1 : B) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : B) ^ n * h - ((thz p u (p - 1 - n) : ℤ) : B) * hsq
lemma au_rQ2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    (z w : B) (hzw : z * w = -1) :
    z ^ (3 * (p - 1)) * aeval w (Ql2 (ZMod p) p u) = -aeval z (Ql2 (ZMod p) p u) := by
  have h := au_refl2 p (thz p u) (-1 : B) (by ring)
    (fun n hn => au_thz_refl p hp hp2 u hu0 hu1 hur hup1z n hn) z w hzw
  unfold Ql2
  simp only [map_sum, map_mul, map_pow, map_sub, map_add, map_one, aeval_X, map_intCast]
  linear_combination h
lemma au_rQ1 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    (z w : B) (hzw : z * w = -1) :
    z ^ (3 * (p - 1)) * aeval w (Ql1 (ZMod p) p u) = -aeval z (Ql1 (ZMod p) p u) := by
  have h := au_refl1 p (thz p u) (-1 : B) (by ring)
    (fun n hn => au_thz_refl p hp hp2 u hu0 hu1 hur hup1z n hn) z w hzw
  unfold Ql1
  simp only [map_sum, map_mul, map_pow, map_sub, map_add, map_one, aeval_X, map_intCast]
  linear_combination h
lemma au_V_alg {B : Type*} [CommRing B]
    (zz P T Mw Mz Lw Lz Aw Bw Az Bz Ppw Pmw Ppz Pmz fw fz Q2w Q2z Q1w Q1z : B)
    (hM : Mz = -(zz * Mw)) (hL : Lz = -(zz * Lw)) (hA : Bz = P * Aw) (hB : Az = -(P * Bw))
    (hPp : Pmz = -(P * Ppw)) (hPm : Ppz = P * Pmw) (hf : fz = T * fw) (hQ2 : Q2z = -(T * Q2w))
    (hQ1 : Q1z = -(T * Q1w)) :
    zz * P * P * T * (2 * Mw * ((2 * Pmw * Bw - 2 * Ppw * Aw) * fw + Aw * Bw * Q2w)
      - Lw * ((Ppw * Aw - Pmw * Bw) * fw + Aw * Bw * Q1w))
    = -(2 * Mz * ((2 * Pmz * Bz - 2 * Ppz * Az) * fz + Az * Bz * Q2z)
      - Lz * ((Ppz * Az - Pmz * Bz) * fz + Az * Bz * Q1z)) := by
  subst hM hL hA hB hPp hPm hf hQ2 hQ1
  ring
lemma au_reflV (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    (z w : B) (hzw : z * w = -1) :
    (z ^ 2) ^ p * z ^ p * z ^ p * z ^ (3 * (p - 1)) * aeval w (Vp p u) = -aeval z (Vp p u) := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hK := au_hK p u hup1z
  have hf := au_rf p hp u hu0 hu1 hur hK z w hzw
  have hQ2 := au_rQ2 p hp hp2 u hu0 hu1 hur hup1z z w hzw
  have hQ1 := au_rQ1 p hp hp2 u hu0 hu1 hur hup1z z w hzw
  have hPp := au_Pp_refl p hp hp2 z w hzw
  have hPm := au_Pm_refl p hp z w hzw
  have hM : (z ^ 2) ^ p * (1 + w - w ^ 2) ^ p = -(1 + z - z ^ 2) ^ p := by
    rw [← mul_pow, show z ^ 2 * (1 + w - w ^ 2) = -(1 + z - z ^ 2) by
      linear_combination (z - z * w + 1) * hzw, hodd.neg_pow]
  have hL : (z ^ 2) ^ p * (1 - 4 * w - w ^ 2) ^ p = -(1 - 4 * z - z ^ 2) ^ p := by
    rw [← mul_pow, show z ^ 2 * (1 - 4 * w - w ^ 2) = -(1 - 4 * z - z ^ 2) by
      linear_combination (-4 * z - z * w + 1) * hzw, hodd.neg_pow]
  have hA : z ^ p * (1 - w) ^ p = (1 + z) ^ p := by
    rw [← mul_pow, show z * (1 - w) = 1 + z by linear_combination (-1 : B) * hzw]
  have hB : z ^ p * (1 + w) ^ p = -(1 - z) ^ p := by
    rw [← mul_pow, show z * (1 + w) = -(1 - z) by linear_combination hzw, hodd.neg_pow]
  unfold Vp
  unfold elM elL
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X, mul_pow]
  linear_combination (au_V_alg ((z ^ 2) ^ p) (z ^ p) (z ^ (3 * (p - 1)))
    ((1 + w - w ^ 2) ^ p) ((1 + z - z ^ 2) ^ p) ((1 - 4 * w - w ^ 2) ^ p) ((1 - 4 * z - z ^ 2) ^ p)
    ((1 - w) ^ p) ((1 + w) ^ p) ((1 - z) ^ p) ((1 + z) ^ p)
    (aeval w (Psp p)) (aeval w (Psm p)) (aeval z (Psp p)) (aeval z (Psm p))
    (aeval w (Pl2 (ZMod p) u p)) (aeval z (Pl2 (ZMod p) u p))
    (aeval w (Ql2 (ZMod p) p u)) (aeval z (Ql2 (ZMod p) p u))
    (aeval w (Ql1 (ZMod p) p u)) (aeval z (Ql1 (ZMod p) p u))
    (by linear_combination hM) (by linear_combination hL) (by linear_combination (-1 : B) * hA)
    (by linear_combination hB) (by linear_combination hPp) (by linear_combination (-1 : B) * hPm)
    (by linear_combination (-1 : B) * hf) (by linear_combination hQ2) (by linear_combination hQ1))
noncomputable def au_rev {K : Type*} [CommRing K] (R : K[X]) (N : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (N + 1), C (R.coeff i * (-1) ^ i) * X ^ (N - i)
lemma au_coeff_rev {K : Type*} [CommRing K] (R : K[X]) (N j : ℕ) :
    (au_rev R N).coeff j = if j ≤ N then R.coeff (N - j) * (-1) ^ (N - j) else 0 := by
  unfold au_rev
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ≤ N
  · rw [if_pos hj, Finset.sum_eq_single (N - j)]
    · rw [if_pos (show j = N - (N - j) by omega)]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (show ¬ (j = N - i) by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [if_neg (show ¬ (j = N - i) by omega)]
lemma au_final (p : ℕ) [Fact p.Prime] (hp : p.Prime) (hp5 : 5 < p) (V f : (ZMod p)[X])
    (hsep : IsCoprime f (derivative f)) (hder : f * derivative V = derivative f * V)
    (hf0 : eval 0 f = 1) (hf1 : eval 1 f ≠ 0) (hV0 : eval 0 V = 0) (hV1 : eval 1 V = 0)
    (hrf : ∀ z w : RatFunc (ZMod p), z * w = -1 → z ^ (3 * (p - 1)) * aeval w f = aeval z f)
    (hrV : ∀ z w : RatFunc (ZMod p), z * w = -1 →
      (z ^ 2) ^ p * z ^ p * z ^ p * z ^ (3 * (p - 1)) * aeval w V = -aeval z V) : V = 0 := by
  have hfne : f ≠ 0 := by
    intro h; rw [h, eval_zero] at hf0; exact zero_ne_one hf0
  have hd : derivative (V * f ^ (p - 1)) = 0 := by
    rw [derivative_mul, derivative_pow]
    have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hc, map_neg, map_one, show p - 1 - 1 = p - 2 by omega,
      show f ^ (p - 1) = f ^ (p - 2) * f by rw [← pow_succ]; congr 1; omega]
    linear_combination f ^ (p - 2) * hder
  have hcV : V * f ^ (p - 1) = (contract p (V * f ^ (p - 1))) ^ p := by
    rw [← ZMod.expand_card, expand_contract p hd hp.ne_zero]
  obtain ⟨R, hR⟩ : f ∣ contract p (V * f ^ (p - 1)) := by
    have hsq : Squarefree f := Polynomial.Separable.squarefree hsep
    rw [← hsq.dvd_pow_iff_dvd hp.ne_zero, ← hcV]
    exact dvd_mul_of_dvd_right (dvd_pow_self f (by omega)) V
  have hVR : V = f * R ^ p := by
    rw [hR, mul_pow] at hcV
    have e : f ^ p = f ^ (p - 1) * f := by rw [← pow_succ]; congr 1; omega
    rw [e] at hcV
    apply mul_right_cancel₀ (pow_ne_zero (p - 1) hfne)
    linear_combination hcV
  have hR0 : eval 0 R = 0 := by
    have h := congrArg (eval 0) hVR
    rw [eval_mul, eval_pow, hf0, one_mul, hV0] at h
    exact (pow_eq_zero_iff hp.ne_zero).mp h.symm
  have hR1 : eval 1 R = 0 := by
    have h := congrArg (eval 1) hVR
    rw [eval_mul, eval_pow, hV1] at h
    exact (pow_eq_zero_iff hp.ne_zero).mp ((mul_eq_zero.mp h.symm).resolve_left hf1)
  obtain ⟨z, hz⟩ : ∃ z : RatFunc (ZMod p), z = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) X :=
    ⟨_, rfl⟩
  have hinj := RatFunc.algebraMap_injective (ZMod p)
  have hz0 : z ≠ 0 := by
    intro h
    apply X_ne_zero (R := ZMod p)
    apply hinj
    rw [map_zero, ← hz, h]
  have hae : ∀ g : (ZMod p)[X], aeval z g = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g := by
    intro g; rw [hz, aeval_algebraMap_apply, aeval_X_left_apply]
  obtain ⟨w, hw⟩ : ∃ w : RatFunc (ZMod p), w = -z⁻¹ := ⟨_, rfl⟩
  have hzw : z * w = -1 := by rw [hw, mul_neg, mul_inv_cancel₀ hz0]
  have hpF : ((p : ℕ) : RatFunc (ZMod p)) = 0 := au_alg_p p
  have hfz : aeval z f ≠ 0 := by
    rw [hae]; intro h; apply hfne; apply hinj; rw [h, map_zero]
  have hRrel : z ^ 4 * aeval w R + aeval z R = 0 := by
    have h1 := hrV z w hzw
    have h2 := hrf z w hzw
    rw [hVR, map_mul, map_mul, map_pow, map_pow] at h1
    have h3 : aeval z f * ((z ^ 4 * aeval w R) ^ p + aeval z R ^ p) = 0 := by
      rw [mul_pow]
      linear_combination h1 - (z ^ 4) ^ p * aeval w R ^ p * h2
    have h4 := (mul_eq_zero.mp h3).resolve_left hfz
    rw [← add_pow_p p hp hpF] at h4
    exact (pow_eq_zero_iff hp.ne_zero).mp h4
  have hrev : ∀ N, R.natDegree ≤ N → z ^ N * aeval w R = aeval z (au_rev R N) := by
    intro N hN
    rw [aeval_eq_sum_range' (by omega : R.natDegree < N + 1), Finset.mul_sum]
    unfold au_rev
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [map_mul, map_pow, aeval_C, aeval_X, Algebra.smul_def, map_neg, map_one]
    have e : z ^ N = z ^ (N - i) * z ^ i := by rw [← pow_add]; congr 1; omega
    have h1 : (z * w) ^ i = (-1) ^ i := by rw [hzw]
    rw [mul_pow] at h1
    rw [e]
    linear_combination (algebraMap (ZMod p) (RatFunc (ZMod p)) (R.coeff i) * z ^ (N - i)) * h1
  have hG : ∀ N, R.natDegree ≤ N → X ^ 4 * au_rev R N + X ^ N * R = 0 := by
    intro N hN
    apply hinj
    rw [map_zero, map_add, map_mul, map_mul, map_pow, map_pow, ← hz, ← hae, ← hae, ← hrev N hN]
    linear_combination z ^ N * hRrel
  have hdeg : R.natDegree ≤ 4 := by
    by_contra hcon
    push_neg at hcon
    have h := congrArg (fun q => coeff q 4) (hG R.natDegree le_rfl)
    have c1 : (X ^ 4 * au_rev R R.natDegree).coeff 4
        = R.coeff R.natDegree * (-1) ^ R.natDegree := by
      rw [coeff_X_pow_mul', if_pos (le_refl 4), Nat.sub_self, au_coeff_rev,
        if_pos (Nat.zero_le _), Nat.sub_zero]
    have c2 : (X ^ R.natDegree * R).coeff 4 = 0 := by
      rw [coeff_X_pow_mul', if_neg (show ¬ (R.natDegree ≤ 4) by omega)]
    simp only [coeff_add, coeff_zero, c1, c2, add_zero] at h
    have hlc : R.leadingCoeff = 0 :=
      (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [leadingCoeff_eq_zero] at hlc
    rw [hlc, natDegree_zero] at hcon
    omega
  have hcj : ∀ j, j ≤ 4 → R.coeff (4 - j) * (-1) ^ (4 - j) + R.coeff j = 0 := by
    intro j hj
    have h := congrArg (fun q => coeff q (4 + j)) (hG 4 hdeg)
    simp only [coeff_add, coeff_zero] at h
    rw [coeff_X_pow_mul', coeff_X_pow_mul', if_pos (show 4 ≤ 4 + j by omega),
      if_pos (show 4 ≤ 4 + j by omega), show 4 + j - 4 = j by omega, au_coeff_rev, if_pos hj] at h
    exact h
  have hr0 : R.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hR0
  have e0 := hcj 0 (by norm_num)
  have e1 := hcj 1 (by norm_num)
  have e2 := hcj 2 (by norm_num)
  simp only [Nat.sub_zero, show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl]
    at e0 e1 e2
  have h2K : (2 : ZMod p) ≠ 0 := by exact_mod_cast au_ne p hp 2 (by norm_num) (by omega)
  have hsum : R.coeff 0 + R.coeff 1 + R.coeff 2 + R.coeff 3 + R.coeff 4 = 0 := by
    have h := hR1
    rw [eval_eq_sum_range' (show R.natDegree < 5 by omega)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add] at h
    exact h
  have hr2 : R.coeff 2 = 0 := by
    have h : (2 : ZMod p) * R.coeff 2 = 0 := by linear_combination e2
    exact (mul_eq_zero.mp h).resolve_left h2K
  have hr4 : R.coeff 4 = 0 := by linear_combination e0 - hr0
  have hr1 : R.coeff 1 = 0 := by
    have h : (2 : ZMod p) * R.coeff 1 = 0 := by linear_combination hsum - hr0 - hr2 - hr4 + e1
    exact (mul_eq_zero.mp h).resolve_left h2K
  have hr3 : R.coeff 3 = 0 := by linear_combination hr1 - e1
  have hRz : R = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ 4
    · interval_cases i <;> assumption
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hVR, hRz, zero_pow hp.ne_zero, mul_zero]
theorem tlaw (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) :
    Vp p u = 0 := by
  haveI := Fact.mk hp
  have hK := au_hK p u hup1z
  exact au_final p hp hp5 (Vp p u) (Pl2 (ZMod p) u p)
    (au_sep p hp hp5 u hu0 hu1 hur hup1z)
    (V_der p hp hp5 u hu0 hu1 hur hup hu2p hup1z)
    (au_f0 p hp u hu0) (au_f1 p hp hp5 u hu0) (au_V0 p u) (au_V1 p hp u)
    (fun z w hzw => au_rf p hp u hu0 hu1 hur hK z w hzw)
    (fun z w hzw => au_reflV p hp hp5 u hu0 hu1 hur hup1z z w hzw)
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def b12t2_H (p : ℕ) (u : ℕ → ℤ) (Dz : ℤ[X]) : (ZMod p)[X] :=
  elM (ZMod p) * elL (ZMod p) * (X * (3 - X) * Pl2 (ZMod p) u p ^ 2
    + X * (1 - X ^ 2) * (Pl2 (ZMod p) u p * derivative (Dz.map (Int.castRingHom (ZMod p)))
      - derivative (Pl2 (ZMod p) u p) * Dz.map (Int.castRingHom (ZMod p))))
lemma b12t2_A2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    φ (A2 x) = A2 (φ x) := by
  simp only [A2, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]
lemma b12t2_A1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    φ (A1 x) = A1 (φ x) := by
  simp only [A1, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]
lemma b12t2_A0_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    φ (A0 x) = A0 (φ x) := by
  simp only [A0, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]
lemma b12t2_Lp_dvd (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n) :
    ((p : ℕ) : ℤ[X]) ^ 2 ∣ Lp (FF u p : ℤ[X]) := by
  have hp1 : 1 ≤ p := hp.one_le
  have h := Lp_FF (B := ℤ) u hu0 hu1 hur (p - 1)
  have e1 : ((p - 1 : ℕ) : ℤ[X]) + 1 = ((p : ℕ) : ℤ[X]) := by
    rw [Nat.cast_sub hp1, Nat.cast_one]; ring
  rw [e1, Nat.sub_add_cancel hp1] at h
  rw [h]
  exact (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).neg_right
set_option maxHeartbeats 4000000 in
lemma b12t2_ser_f (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n) :
    ∃ E : PowerSeries ℤ, ((A2 (X : ℤ[X]) * (1 + X) ^ 2 * derivative (derivative (Pl2 ℤ u p)) + (A1 (X : ℤ[X]) * (1 + X) ^ 2 - 2 * (2 * ((p : ℕ) : ℤ[X]) - 2) * A2 (X : ℤ[X]) * (1 + X)) * derivative (Pl2 ℤ u p) + ((2 * ((p : ℕ) : ℤ[X]) - 2) * (2 * ((p : ℕ) : ℤ[X]) - 1) * A2 (X : ℤ[X]) - (2 * ((p : ℕ) : ℤ[X]) - 2) * A1 (X : ℤ[X]) * (1 + X) + A0 (X : ℤ[X]) * (1 + X) ^ 2) * Pl2 ℤ u p : ℤ[X]) : PowerSeries ℤ)
      = ((p : ℕ) : PowerSeries ℤ) ^ 2 * E := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 := hp.two_le
  obtain ⟨W, hW⟩ := b12t2_Lp_dvd p hp u hu0 hu1 hur
  have hpull := pull1 isDer_dP PowerSeries.X ipP imP dP_X ipP_mul imP_mul (FF u p)
  rw [hW] at hpull
  simp only [map_mul, map_pow, map_natCast] at hpull
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ[X] →+* PowerSeries ℤ, ψ = Polynomial.coeToPowerSeries.ringHom := ⟨_, rfl⟩
  have hψX : ψ X = PowerSeries.X := by
    rw [hψ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hder : ∀ q : ℤ[X], ψ (derivative q) = dP (ψ q) := by
    intro q
    rw [hψ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      dP_apply, PowerSeries.derivative_coe]
  have hf := Pl2_hom ψ PowerSeries.X ipP hψX ipP_mul u p
  rw [← ev_FF] at hf
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← hψ]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one,
    b12t2_A2_map, b12t2_A1_map, b12t2_A0_map, hψX, hder]
  have hbN : ipP ^ (2 * (p - 1)) * (1 + PowerSeries.X) ^ (2 * (p - 1)) = 1 := by
    rw [← mul_pow, ipP_mul, one_pow]
  have hdip := der_inv_p isDer_dP PowerSeries.X ipP dP_X ipP_mul
  have hM : ipP ^ (2 * (p - 1) - 1) * ipP = ipP ^ (2 * (p - 1)) := by
    rw [← pow_succ]; congr 1; omega
  have hdipN : dP (ipP ^ (2 * (p - 1)))
      = -(((2 * (p - 1) : ℕ) : PowerSeries ℤ)) * ipP * ipP ^ (2 * (p - 1)) := by
    rw [isDer_dP.pow', hdip, ← hM]; ring
  have hG1 : ev (Xi PowerSeries.X ipP) (FF u p) = ipP ^ (2 * (p - 1)) * ψ (Pl2 ℤ u p) := by
    rw [hf]
    linear_combination (-(ev (Xi PowerSeries.X ipP) (FF u p))) * hbN
  have h' : ∀ a b : PowerSeries ℤ, dP (a * b) = a * dP b + dP a * b := isDer_dP
  have hd1 : dP (ev (Xi PowerSeries.X ipP) (FF u p)) = ipP ^ (2 * (p - 1)) * dP (ψ (Pl2 ℤ u p))
      - ((2 * (p - 1) : ℕ) : PowerSeries ℤ) * ipP * ipP ^ (2 * (p - 1)) * ψ (Pl2 ℤ u p) := by
    rw [hG1, h', hdipN]; ring
  have hd2 : dP (dP (ev (Xi PowerSeries.X ipP) (FF u p)))
      = ipP ^ (2 * (p - 1)) * dP (dP (ψ (Pl2 ℤ u p)))
        - 2 * ((2 * (p - 1) : ℕ) : PowerSeries ℤ) * ipP * ipP ^ (2 * (p - 1)) * dP (ψ (Pl2 ℤ u p))
        + ((2 * (p - 1) : ℕ) : PowerSeries ℤ) * (((2 * (p - 1) : ℕ) : PowerSeries ℤ) + 1) * ipP ^ 2
          * ipP ^ (2 * (p - 1)) * ψ (Pl2 ℤ u p) := by
    rw [hd1]
    simp only [map_sub, h', hdipN, hdip, isDer_dP.natCast]
    ring
  rw [hd2, hd1, hG1] at hpull
  have hc : ((2 * (p - 1) : ℕ) : PowerSeries ℤ) = 2 * ((p : ℕ) : PowerSeries ℤ) - 2 := by
    rw [Nat.cast_mul, Nat.cast_sub hp1]; push_cast; ring
  have hip := ipP_mul
  refine ⟨(1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ (2 * (p - 1)) * C1 PowerSeries.X imP
    * ev (Xi PowerSeries.X ipP) W, ?_⟩
  generalize dP (dP (ψ (Pl2 ℤ u p))) = F2 at hpull ⊢
  generalize dP (ψ (Pl2 ℤ u p)) = F1 at hpull ⊢
  generalize ψ (Pl2 ℤ u p) = F0 at hpull ⊢
  generalize ipP ^ (2 * (p - 1)) = ipN at hpull hbN ⊢
  generalize ((1 : PowerSeries ℤ) + PowerSeries.X) ^ (2 * (p - 1)) = bN at hbN ⊢
  generalize ((2 * (p - 1) : ℕ) : PowerSeries ℤ) = c at hpull hc ⊢
  generalize ((p : ℕ) : PowerSeries ℤ) = P at hpull hc ⊢
  generalize A2 (PowerSeries.X : PowerSeries ℤ) = a2 at hpull ⊢
  generalize A1 (PowerSeries.X : PowerSeries ℤ) = a1 at hpull ⊢
  generalize A0 (PowerSeries.X : PowerSeries ℤ) = a0 at hpull ⊢
  generalize C1 (PowerSeries.X : PowerSeries ℤ) imP = c1 at hpull ⊢
  generalize ev (Xi PowerSeries.X ipP) W = w at hpull ⊢
  generalize ipP = ip at hpull hip ⊢
  generalize (PowerSeries.X : PowerSeries ℤ) = x at hpull hip ⊢
  linear_combination ((1 + x) ^ 2 * bN) * hpull + (F0 * a1 * bN * c * ipN * x + F0 * a1 * bN * c * ipN - F0 * a2 * bN * c ^ 2 * ip * ipN * x - F0 * a2 * bN * c ^ 2 * ip * ipN - F0 * a2 * bN * c ^ 2 * ipN - F0 * a2 * bN * c * ip * ipN * x - F0 * a2 * bN * c * ip * ipN - F0 * a2 * bN * c * ipN + 2 * F1 * a2 * bN * c * ipN * x + 2 * F1 * a2 * bN * c * ipN) * hip + (-F0 * a0 * x ^ 2 - 2 * F0 * a0 * x - F0 * a0 + F0 * a1 * c * x + F0 * a1 * c - F0 * a2 * c ^ 2 - F0 * a2 * c - F1 * a1 * x ^ 2 - 2 * F1 * a1 * x - F1 * a1 + 2 * F1 * a2 * c * x + 2 * F1 * a2 * c - F2 * a2 * x ^ 2 - 2 * F2 * a2 * x - F2 * a2) * hbN + (-2 * F0 * P * a2 + F0 * a1 * x + F0 * a1 - F0 * a2 * c + F0 * a2 + 2 * F1 * a2 * x + 2 * F1 * a2) * hc
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
set_option maxHeartbeats 4000000 in
lemma b12t2_ser_g (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n) :
    ∃ E : PowerSeries ℤ, ((A2 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2 * derivative (derivative (Pl1 ℤ u p)) + (A2 (X : ℤ[X]) * (4 * (1 + X) * (1 - X) ^ 2 + 2 * (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 - X)) + A1 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2) * derivative (Pl1 ℤ u p) + (A2 (X : ℤ[X]) * (2 * (1 - X) ^ 2 + 4 * (1 + X) * ((p : ℕ) : ℤ[X]) * (1 - X) + (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 + ((p : ℕ) : ℤ[X]))) + A1 (X : ℤ[X]) * (2 * (1 + X) * (1 - X) ^ 2 + (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 - X)) + A0 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2) * Pl1 ℤ u p : ℤ[X]) : PowerSeries ℤ)
      = ((p : ℕ) : PowerSeries ℤ) ^ 2 * E := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 := hp.two_le
  obtain ⟨W, hW⟩ := b12t2_Lp_dvd p hp u hu0 hu1 hur
  have hpull := pull2 isDer_dP PowerSeries.X ipP imP dP_X ipP_mul imP_mul (FF u p)
  rw [hW] at hpull
  simp only [map_mul, map_pow, map_natCast] at hpull
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ[X] →+* PowerSeries ℤ, ψ = Polynomial.coeToPowerSeries.ringHom := ⟨_, rfl⟩
  have hψX : ψ X = PowerSeries.X := by
    rw [hψ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hder : ∀ q : ℤ[X], ψ (derivative q) = dP (ψ q) := by
    intro q
    rw [hψ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      dP_apply, PowerSeries.derivative_coe]
  have hg := Pl1_hom ψ PowerSeries.X imP hψX imP_mul u p
  rw [← ev_FF] at hg
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← hψ]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one,
    b12t2_A2_map, b12t2_A1_map, b12t2_A0_map, hψX, hder]
  have haq : imP ^ (p - 1) * (1 - PowerSeries.X) ^ (p - 1) = 1 := by
    rw [← mul_pow, imP_mul, one_pow]
  have hdim := der_inv_m isDer_dP PowerSeries.X imP dP_X imP_mul
  have hM : imP ^ (p - 1 - 1) * imP = imP ^ (p - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hdimQ : dP (imP ^ (p - 1)) = ((p - 1 : ℕ) : PowerSeries ℤ) * imP * imP ^ (p - 1) := by
    rw [isDer_dP.pow', hdim, ← hM]; ring
  have hG2 : Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u p)
      = (1 + PowerSeries.X) * (1 + PowerSeries.X) * imP * imP ^ (p - 1) * ψ (Pl1 ℤ u p) := by
    rw [hg]
    unfold Mu
    linear_combination (-((1 + PowerSeries.X) ^ 2 * imP * ev (Xi2 PowerSeries.X imP) (FF u p))) * haq
  have h' : ∀ a b : PowerSeries ℤ, dP (a * b) = a * dP b + dP a * b := isDer_dP
  have hd1 : dP (Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u p))
      = imP * imP ^ (p - 1) * (PowerSeries.X + 1) * (ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP * PowerSeries.X + ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP + ψ (Pl1 ℤ u p) * imP * PowerSeries.X + ψ (Pl1 ℤ u p) * imP + 2 * ψ (Pl1 ℤ u p) + dP (ψ (Pl1 ℤ u p)) * PowerSeries.X + dP (ψ (Pl1 ℤ u p))) := by
    rw [hG2]
    simp only [h', map_add, dP_X, isDer_dP.one, hdim, hdimQ]
    ring
  have hd2 : dP (dP (Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u p)))
      = ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) ^ 2 * imP ^ 3 * imP ^ (p - 1) * PowerSeries.X ^ 2 + 2 * ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) ^ 2 * imP ^ 3 * imP ^ (p - 1) * PowerSeries.X + ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) ^ 2 * imP ^ 3 * imP ^ (p - 1) + 3 * ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 3 * imP ^ (p - 1) * PowerSeries.X ^ 2 + 6 * ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 3 * imP ^ (p - 1) * PowerSeries.X + 3 * ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 3 * imP ^ (p - 1) + 4 * ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 2 * imP ^ (p - 1) * PowerSeries.X + 4 * ψ (Pl1 ℤ u p) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 2 * imP ^ (p - 1) + 2 * ψ (Pl1 ℤ u p) * imP ^ 3 * imP ^ (p - 1) * PowerSeries.X ^ 2 + 4 * ψ (Pl1 ℤ u p) * imP ^ 3 * imP ^ (p - 1) * PowerSeries.X + 2 * ψ (Pl1 ℤ u p) * imP ^ 3 * imP ^ (p - 1) + 4 * ψ (Pl1 ℤ u p) * imP ^ 2 * imP ^ (p - 1) * PowerSeries.X + 4 * ψ (Pl1 ℤ u p) * imP ^ 2 * imP ^ (p - 1) + 2 * ψ (Pl1 ℤ u p) * imP * imP ^ (p - 1) + 2 * dP (ψ (Pl1 ℤ u p)) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 2 * imP ^ (p - 1) * PowerSeries.X ^ 2 + 4 * dP (ψ (Pl1 ℤ u p)) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 2 * imP ^ (p - 1) * PowerSeries.X + 2 * dP (ψ (Pl1 ℤ u p)) * ((p - 1 : ℕ) : PowerSeries ℤ) * imP ^ 2 * imP ^ (p - 1) + 2 * dP (ψ (Pl1 ℤ u p)) * imP ^ 2 * imP ^ (p - 1) * PowerSeries.X ^ 2 + 4 * dP (ψ (Pl1 ℤ u p)) * imP ^ 2 * imP ^ (p - 1) * PowerSeries.X + 2 * dP (ψ (Pl1 ℤ u p)) * imP ^ 2 * imP ^ (p - 1) + 4 * dP (ψ (Pl1 ℤ u p)) * imP * imP ^ (p - 1) * PowerSeries.X + 4 * dP (ψ (Pl1 ℤ u p)) * imP * imP ^ (p - 1) + dP (dP (ψ (Pl1 ℤ u p))) * imP * imP ^ (p - 1) * PowerSeries.X ^ 2 + 2 * dP (dP (ψ (Pl1 ℤ u p))) * imP * imP ^ (p - 1) * PowerSeries.X + dP (dP (ψ (Pl1 ℤ u p))) * imP * imP ^ (p - 1) := by
    rw [hd1]
    simp only [h', map_add, dP_X, isDer_dP.one, hdim, hdimQ, isDer_dP.natCast, isDer_dP.ofNat]
    ring
  rw [hd2, hd1, hG2] at hpull
  have hcq : ((p - 1 : ℕ) : PowerSeries ℤ) = ((p : ℕ) : PowerSeries ℤ) - 1 := by
    rw [Nat.cast_sub hp1]; push_cast; ring
  have him := imP_mul
  refine ⟨(1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X) ^ (p - 1) * C2 PowerSeries.X
    * ev (Xi2 PowerSeries.X imP) W, ?_⟩
  generalize dP (dP (ψ (Pl1 ℤ u p))) = H2 at hpull ⊢
  generalize dP (ψ (Pl1 ℤ u p)) = H1 at hpull ⊢
  generalize ψ (Pl1 ℤ u p) = H0 at hpull ⊢
  generalize imP ^ (p - 1) = imQ at hpull haq ⊢
  generalize ((1 : PowerSeries ℤ) - PowerSeries.X) ^ (p - 1) = aq at haq ⊢
  generalize ((p - 1 : ℕ) : PowerSeries ℤ) = cq at hpull hcq ⊢
  generalize ((p : ℕ) : PowerSeries ℤ) = P at hpull hcq ⊢
  generalize A2 (PowerSeries.X : PowerSeries ℤ) = a2 at hpull ⊢
  generalize A1 (PowerSeries.X : PowerSeries ℤ) = a1 at hpull ⊢
  generalize A0 (PowerSeries.X : PowerSeries ℤ) = a0 at hpull ⊢
  generalize C2 (PowerSeries.X : PowerSeries ℤ) = c2 at hpull ⊢
  generalize ev (Xi2 PowerSeries.X imP) W = w at hpull ⊢
  generalize imP = im at hpull him ⊢
  generalize (PowerSeries.X : PowerSeries ℤ) = x at hpull him ⊢
  linear_combination ((1 - x) ^ 3 * aq) * hpull + (-H0 * a0 * aq * imQ * x ^ 4 + 2 * H0 * a0 * aq * imQ * x ^ 2 - H0 * a0 * aq * imQ - H0 * a1 * aq * cq * im * imQ * x ^ 4 + 2 * H0 * a1 * aq * cq * im * imQ * x ^ 2 - H0 * a1 * aq * cq * im * imQ + H0 * a1 * aq * cq * imQ * x ^ 3 + H0 * a1 * aq * cq * imQ * x ^ 2 - H0 * a1 * aq * cq * imQ * x - H0 * a1 * aq * cq * imQ - H0 * a1 * aq * im * imQ * x ^ 4 + 2 * H0 * a1 * aq * im * imQ * x ^ 2 - H0 * a1 * aq * im * imQ - H0 * a1 * aq * imQ * x ^ 3 + 3 * H0 * a1 * aq * imQ * x ^ 2 + H0 * a1 * aq * imQ * x - 3 * H0 * a1 * aq * imQ - H0 * a2 * aq * cq ^ 2 * im ^ 2 * imQ * x ^ 4 + 2 * H0 * a2 * aq * cq ^ 2 * im ^ 2 * imQ * x ^ 2 - H0 * a2 * aq * cq ^ 2 * im ^ 2 * imQ + H0 * a2 * aq * cq ^ 2 * im * imQ * x ^ 3 + H0 * a2 * aq * cq ^ 2 * im * imQ * x ^ 2 - H0 * a2 * aq * cq ^ 2 * im * imQ * x - H0 * a2 * aq * cq ^ 2 * im * imQ - H0 * a2 * aq * cq ^ 2 * imQ * x ^ 2 - 2 * H0 * a2 * aq * cq ^ 2 * imQ * x - H0 * a2 * aq * cq ^ 2 * imQ - 3 * H0 * a2 * aq * cq * im ^ 2 * imQ * x ^ 4 + 6 * H0 * a2 * aq * cq * im ^ 2 * imQ * x ^ 2 - 3 * H0 * a2 * aq * cq * im ^ 2 * imQ - H0 * a2 * aq * cq * im * imQ * x ^ 3 + 7 * H0 * a2 * aq * cq * im * imQ * x ^ 2 + H0 * a2 * aq * cq * im * imQ * x - 7 * H0 * a2 * aq * cq * im * imQ + H0 * a2 * aq * cq * imQ * x ^ 2 - 6 * H0 * a2 * aq * cq * imQ * x - 7 * H0 * a2 * aq * cq * imQ - 2 * H0 * a2 * aq * im ^ 2 * imQ * x ^ 4 + 4 * H0 * a2 * aq * im ^ 2 * imQ * x ^ 2 - 2 * H0 * a2 * aq * im ^ 2 * imQ - 2 * H0 * a2 * aq * im * imQ * x ^ 3 + 6 * H0 * a2 * aq * im * imQ * x ^ 2 + 2 * H0 * a2 * aq * im * imQ * x - 6 * H0 * a2 * aq * im * imQ - 8 * H0 * a2 * aq * imQ - H1 * a1 * aq * imQ * x ^ 4 + 2 * H1 * a1 * aq * imQ * x ^ 2 - H1 * a1 * aq * imQ - 2 * H1 * a2 * aq * cq * im * imQ * x ^ 4 + 4 * H1 * a2 * aq * cq * im * imQ * x ^ 2 - 2 * H1 * a2 * aq * cq * im * imQ + 2 * H1 * a2 * aq * cq * imQ * x ^ 3 + 2 * H1 * a2 * aq * cq * imQ * x ^ 2 - 2 * H1 * a2 * aq * cq * imQ * x - 2 * H1 * a2 * aq * cq * imQ - 2 * H1 * a2 * aq * im * imQ * x ^ 4 + 4 * H1 * a2 * aq * im * imQ * x ^ 2 - 2 * H1 * a2 * aq * im * imQ - 2 * H1 * a2 * aq * imQ * x ^ 3 + 6 * H1 * a2 * aq * imQ * x ^ 2 + 2 * H1 * a2 * aq * imQ * x - 6 * H1 * a2 * aq * imQ - H2 * a2 * aq * imQ * x ^ 4 + 2 * H2 * a2 * aq * imQ * x ^ 2 - H2 * a2 * aq * imQ) * him + (-H0 * a0 * x ^ 4 + 2 * H0 * a0 * x ^ 2 - H0 * a0 + H0 * a1 * cq * x ^ 3 + H0 * a1 * cq * x ^ 2 - H0 * a1 * cq * x - H0 * a1 * cq - H0 * a1 * x ^ 3 + 3 * H0 * a1 * x ^ 2 + H0 * a1 * x - 3 * H0 * a1 - H0 * a2 * cq ^ 2 * x ^ 2 - 2 * H0 * a2 * cq ^ 2 * x - H0 * a2 * cq ^ 2 + H0 * a2 * cq * x ^ 2 - 6 * H0 * a2 * cq * x - 7 * H0 * a2 * cq - 8 * H0 * a2 - H1 * a1 * x ^ 4 + 2 * H1 * a1 * x ^ 2 - H1 * a1 + 2 * H1 * a2 * cq * x ^ 3 + 2 * H1 * a2 * cq * x ^ 2 - 2 * H1 * a2 * cq * x - 2 * H1 * a2 * cq - 2 * H1 * a2 * x ^ 3 + 6 * H1 * a2 * x ^ 2 + 2 * H1 * a2 * x - 6 * H1 * a2 - H2 * a2 * x ^ 4 + 2 * H2 * a2 * x ^ 2 - H2 * a2) * haq + (-H0 * P * a2 * x ^ 2 - 2 * H0 * P * a2 * x - H0 * P * a2 + H0 * a1 * x ^ 3 + H0 * a1 * x ^ 2 - H0 * a1 * x - H0 * a1 - H0 * a2 * cq * x ^ 2 - 2 * H0 * a2 * cq * x - H0 * a2 * cq + 2 * H0 * a2 * x ^ 2 - 4 * H0 * a2 * x - 6 * H0 * a2 + 2 * H1 * a2 * x ^ 3 + 2 * H1 * a2 * x ^ 2 - 2 * H1 * a2 * x - 2 * H1 * a2) * hcq
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
set_option maxHeartbeats 4000000 in
theorem b12t2_H_der (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (Dz : ℤ[X]) (hD : Pl1 ℤ u p = Pl2 ℤ u p + C ((p : ℕ) : ℤ) * Dz) :
    derivative (b12t2_H p u Dz) = 0 := by
  haveI := Fact.mk hp
  obtain ⟨E1, hE1⟩ := b12t2_ser_f p hp u hu0 hu1 hur
  obtain ⟨E2, hE2⟩ := b12t2_ser_g p hp u hu0 hu1 hur
  rw [C_eq_natCast] at hD
  have hQ : ((p : ℕ) : ℤ[X]) * (-Dz * derivative (Pl2 ℤ u p) * A1 (X : ℤ[X]) * X ^ 4 + 2 * Dz * derivative (Pl2 ℤ u p) * A1 (X : ℤ[X]) * X ^ 2 - Dz * derivative (Pl2 ℤ u p) * A1 (X : ℤ[X]) - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 3 + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 2 + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) - Dz * derivative (derivative (Pl2 ℤ u p)) * A2 (X : ℤ[X]) * X ^ 4 + 2 * Dz * derivative (derivative (Pl2 ℤ u p)) * A2 (X : ℤ[X]) * X ^ 2 - Dz * derivative (derivative (Pl2 ℤ u p)) * A2 (X : ℤ[X]) + derivative Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 4 - 2 * derivative Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 2 + derivative Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) + 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 3 - 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 - 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X + 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) + derivative (derivative Dz) * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 4 - 2 * derivative (derivative Dz) * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 + derivative (derivative Dz) * Pl2 ℤ u p * A2 (X : ℤ[X]) + Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) * X ^ 3 - 3 * Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) * X ^ 2 - Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) * X + 3 * Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) + 3 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X ^ 2 - 10 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X + 11 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) + 2 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 3 - 6 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 2 - 2 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X + 6 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) + ((p : ℕ) : ℤ[X]) ^ 2 * (-3 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 + 10 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X - 3 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X])) + ((p : ℕ) : ℤ[X]) * (Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 3 - 3 * Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 2 - Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X + 3 * Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) + 3 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 - 10 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X + 11 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 3 - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 2 - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) - 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 3 - 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 + 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X + 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) - 3 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X ^ 2 + 10 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X - 3 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X])))
      = Pl2 ℤ u p * (A2 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2 * derivative (derivative (Pl1 ℤ u p)) + (A2 (X : ℤ[X]) * (4 * (1 + X) * (1 - X) ^ 2 + 2 * (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 - X)) + A1 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2) * derivative (Pl1 ℤ u p) + (A2 (X : ℤ[X]) * (2 * (1 - X) ^ 2 + 4 * (1 + X) * ((p : ℕ) : ℤ[X]) * (1 - X) + (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 + ((p : ℕ) : ℤ[X]))) + A1 (X : ℤ[X]) * (2 * (1 + X) * (1 - X) ^ 2 + (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 - X)) + A0 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2) * Pl1 ℤ u p)
        - (X - 1) ^ 2 * Pl1 ℤ u p * (A2 (X : ℤ[X]) * (1 + X) ^ 2 * derivative (derivative (Pl2 ℤ u p)) + (A1 (X : ℤ[X]) * (1 + X) ^ 2 - 2 * (2 * ((p : ℕ) : ℤ[X]) - 2) * A2 (X : ℤ[X]) * (1 + X)) * derivative (Pl2 ℤ u p) + ((2 * ((p : ℕ) : ℤ[X]) - 2) * (2 * ((p : ℕ) : ℤ[X]) - 1) * A2 (X : ℤ[X]) - (2 * ((p : ℕ) : ℤ[X]) - 2) * A1 (X : ℤ[X]) * (1 + X) + A0 (X : ℤ[X]) * (1 + X) ^ 2) * Pl2 ℤ u p) := by
    rw [hD]
    simp only [derivative_add, derivative_mul, derivative_natCast, zero_mul, zero_add]
    ring
  generalize (A2 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2 * derivative (derivative (Pl1 ℤ u p)) + (A2 (X : ℤ[X]) * (4 * (1 + X) * (1 - X) ^ 2 + 2 * (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 - X)) + A1 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2) * derivative (Pl1 ℤ u p) + (A2 (X : ℤ[X]) * (2 * (1 - X) ^ 2 + 4 * (1 + X) * ((p : ℕ) : ℤ[X]) * (1 - X) + (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 + ((p : ℕ) : ℤ[X]))) + A1 (X : ℤ[X]) * (2 * (1 + X) * (1 - X) ^ 2 + (1 + X) ^ 2 * ((p : ℕ) : ℤ[X]) * (1 - X)) + A0 (X : ℤ[X]) * (1 - X) ^ 2 * (1 + X) ^ 2) * Pl1 ℤ u p : ℤ[X]) = Og at hQ hE2
  generalize (A2 (X : ℤ[X]) * (1 + X) ^ 2 * derivative (derivative (Pl2 ℤ u p)) + (A1 (X : ℤ[X]) * (1 + X) ^ 2 - 2 * (2 * ((p : ℕ) : ℤ[X]) - 2) * A2 (X : ℤ[X]) * (1 + X)) * derivative (Pl2 ℤ u p) + ((2 * ((p : ℕ) : ℤ[X]) - 2) * (2 * ((p : ℕ) : ℤ[X]) - 1) * A2 (X : ℤ[X]) - (2 * ((p : ℕ) : ℤ[X]) - 2) * A1 (X : ℤ[X]) * (1 + X) + A0 (X : ℤ[X]) * (1 + X) ^ 2) * Pl2 ℤ u p : ℤ[X]) = Of at hQ hE1
  generalize hQd : (-Dz * derivative (Pl2 ℤ u p) * A1 (X : ℤ[X]) * X ^ 4 + 2 * Dz * derivative (Pl2 ℤ u p) * A1 (X : ℤ[X]) * X ^ 2 - Dz * derivative (Pl2 ℤ u p) * A1 (X : ℤ[X]) - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 3 + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 2 + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) - Dz * derivative (derivative (Pl2 ℤ u p)) * A2 (X : ℤ[X]) * X ^ 4 + 2 * Dz * derivative (derivative (Pl2 ℤ u p)) * A2 (X : ℤ[X]) * X ^ 2 - Dz * derivative (derivative (Pl2 ℤ u p)) * A2 (X : ℤ[X]) + derivative Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 4 - 2 * derivative Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 2 + derivative Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) + 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 3 - 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 - 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X + 4 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) + derivative (derivative Dz) * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 4 - 2 * derivative (derivative Dz) * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 + derivative (derivative Dz) * Pl2 ℤ u p * A2 (X : ℤ[X]) + Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) * X ^ 3 - 3 * Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) * X ^ 2 - Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) * X + 3 * Pl2 ℤ u p ^ 2 * A1 (X : ℤ[X]) + 3 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X ^ 2 - 10 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X + 11 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) + 2 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 3 - 6 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 2 - 2 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X + 6 * Pl2 ℤ u p * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) + ((p : ℕ) : ℤ[X]) ^ 2 * (-3 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 + 10 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X - 3 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X])) + ((p : ℕ) : ℤ[X]) * (Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 3 - 3 * Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X ^ 2 - Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) * X + 3 * Dz * Pl2 ℤ u p * A1 (X : ℤ[X]) + 3 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 - 10 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X + 11 * Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 3 - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X ^ 2 - 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) * X + 4 * Dz * derivative (Pl2 ℤ u p) * A2 (X : ℤ[X]) - 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 3 - 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X ^ 2 + 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) * X + 2 * derivative Dz * Pl2 ℤ u p * A2 (X : ℤ[X]) - 3 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X ^ 2 + 10 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X]) * X - 3 * Pl2 ℤ u p ^ 2 * A2 (X : ℤ[X])) : ℤ[X]) = Qz at hQ
  have hQs := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hQ
  simp only [map_mul, map_sub, map_pow, map_natCast, Polynomial.coeToPowerSeries.ringHom_apply] at hQs
  rw [hE1, hE2] at hQs
  have hp0 : ((p : ℕ) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have h2 := congrArg (PowerSeries.constantCoeff (R := ℤ)) h
    rw [map_natCast, map_zero] at h2
    exact hp.ne_zero (by exact_mod_cast h2)
  have hQe : ((Qz : ℤ[X]) : PowerSeries ℤ) = ((p : ℕ) : PowerSeries ℤ)
      * (((Pl2 ℤ u p : ℤ[X]) : PowerSeries ℤ) * E2
        - ((X - 1 : ℤ[X]) : PowerSeries ℤ) ^ 2 * ((Pl1 ℤ u p : ℤ[X]) : PowerSeries ℤ) * E1) := by
    apply mul_left_cancel₀ hp0
    rw [hQs]
    push_cast
    ring
  have hQ0 : Qz.map (Int.castRingHom (ZMod p)) = 0 := by
    ext n
    rw [coeff_map, coeff_zero]
    have h := congrArg (PowerSeries.coeff n) hQe
    rw [Polynomial.coeff_coe, ← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul] at h
    rw [h, eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rw [← hQd] at hQ0
  simp only [A2, A1, A0, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_natCast, Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_neg,
    ← derivative_map, Pl2_map] at hQ0
  have hpX : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C p, ZMod.natCast_self, map_zero]
  rw [hpX] at hQ0
  have key : X * (X - 1) ^ 2 * (X + 1) ^ 3 * derivative (b12t2_H p u Dz) = 0 := by
    unfold b12t2_H elM elL
    simp only [pow_two, derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_one,
      derivative_ofNat]
    linear_combination (-1 : (ZMod p)[X]) * hQ0
  have h1 : (X : (ZMod p)[X]) ≠ 0 := X_ne_zero
  have h2 : (X - 1 : (ZMod p)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : ZMod p)
  have h3 : (X + 1 : (ZMod p)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (-1 : ZMod p)
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero 2 h2)) (pow_ne_zero 3 h3) h
  · exact h
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
lemma b12t2_two_ne (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast au_ne p hp 2 (by norm_num) (by omega)
lemma b12t2_five_ne (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) : (5 : ZMod p) ≠ 0 := by
  exact_mod_cast au_ne p hp 5 (by norm_num) (by omega)
lemma b12t2_three_ne (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast au_ne p hp 3 (by norm_num) (by omega)
lemma b12t2_nd_add {R : Type*} [Semiring R] {f g : R[X]} {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) : (f + g).natDegree ≤ max m n :=
  (natDegree_add_le _ _).trans (max_le_max hf hg)
lemma b12t2_nd_sub {R : Type*} [Ring R] {f g : R[X]} {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) : (f - g).natDegree ≤ max m n :=
  (natDegree_sub_le _ _).trans (max_le_max hf hg)
lemma b12t2_f1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) :
    eval 1 (Pl2 (ZMod p) u p) = 1 := by
  haveI := Fact.mk hp
  have h2 := b12t2_two_ne p hp hp5
  unfold Pl2
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp only [hu0, Int.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero, mul_zero, eval_mul,
      eval_pow, eval_add, eval_sub, eval_one, eval_X]
    rw [one_add_one_eq_two, pow_mul', ZMod.pow_card_sub_one_eq_one h2, one_pow]
  · intro n _ hn
    simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h
lemma b12t2_fm1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ)
    (hK : ((u (p - 1) : ℤ) : ZMod p) = 1) :
    eval (-1) (Pl2 (ZMod p) u p) = 1 := by
  haveI := Fact.mk hp
  have h2 := b12t2_two_ne p hp hp5
  have hp2 : p ≠ 2 := by omega
  have hev : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m, by omega⟩
  unfold Pl2
  rw [eval_finsetSum, Finset.sum_eq_single (p - 1)]
  · simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_add, eval_one, eval_intCast, Nat.sub_self,
      mul_zero, pow_zero, mul_one, hK, one_mul]
    rw [hev.neg_one_pow, one_mul, show (1 - -1 : ZMod p) = 2 by ring, pow_mul',
      ZMod.pow_card_sub_one_eq_one h2, one_pow]
  · intro n hn hne
    have hn' := Finset.mem_range.mp hn
    have hpos : 2 * (p - 1 - n) ≠ 0 := by omega
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_add, eval_one, add_neg_cancel,
      zero_pow hpos, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
lemma b12t2_deg_Pl2 (S : Type*) [CommRing S] (p : ℕ) (u : ℕ → ℤ) :
    (Pl2 S u p).natDegree ≤ 3 * p - 3 := by
  unfold Pl2
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have hn' := Finset.mem_range.mp hn
  exact (deg_term2 _ _ _ _).trans (by omega)
lemma b12t2_deg_Pl1 (S : Type*) [CommRing S] (p : ℕ) (u : ℕ → ℤ) :
    (Pl1 S u p).natDegree ≤ 3 * p - 3 := by
  unfold Pl1
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have hn' := Finset.mem_range.mp hn
  exact (deg_term _ _ _ _).trans (by omega)
lemma b12t2_deg_Dz (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (Dz : ℤ[X])
    (hD : Pl1 ℤ u p = Pl2 ℤ u p + C ((p : ℕ) : ℤ) * Dz) : Dz.natDegree ≤ 3 * p - 3 := by
  have e : C ((p : ℕ) : ℤ) * Dz = Pl1 ℤ u p - Pl2 ℤ u p := by rw [hD]; ring
  have h1 : (C ((p : ℕ) : ℤ) * Dz).natDegree ≤ 3 * p - 3 := by
    rw [e]
    exact (natDegree_sub_le _ _).trans (max_le (b12t2_deg_Pl1 ℤ p u) (b12t2_deg_Pl2 ℤ p u))
  rwa [natDegree_C_mul (by exact_mod_cast hp.ne_zero)] at h1
lemma b12t2_cop_pm (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    IsCoprime (X - 1 : (ZMod p)[X]) (X + 1) := by
  haveI := Fact.mk hp
  have h2 := b12t2_two_ne p hp hp5
  refine ⟨-C (2 : ZMod p)⁻¹, C (2 : ZMod p)⁻¹, ?_⟩
  have hi : C ((2 : ZMod p)⁻¹) * (2 : (ZMod p)[X]) = 1 := by
    rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ h2, C_1]
  linear_combination hi
set_option maxHeartbeats 2000000 in
theorem b12t2_H_eq (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (Dz : ℤ[X]) (hD : Pl1 ℤ u p = Pl2 ℤ u p + C ((p : ℕ) : ℤ) * Dz) :
    b12t2_H p u Dz = (X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p := by
  haveI := Fact.mk hp
  have hK := au_hK p u hup1z
  have hp1 : 1 ≤ p := hp.one_le
  have h2 := b12t2_two_ne p hp hp5
  have h5 := b12t2_five_ne p hp hp5
  have hdH := b12t2_H_der p hp hp5 u hu0 hu1 hur Dz hD
  have hdS : derivative (b12t2_H p u Dz - (X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p) = 0 := by
    rw [derivative_sub, hdH, av_der_pow_p, sub_zero]
  obtain ⟨s, hs⟩ : ∃ s : (ZMod p)[X],
      b12t2_H p u Dz - (X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p = s ^ p :=
    by
      have e := expand_contract p hdS hp.ne_zero
      rw [ZMod.expand_card] at e
      exact ⟨_, e.symm⟩
  have hdf : (Pl2 (ZMod p) u p).natDegree ≤ 3 * p - 3 := b12t2_deg_Pl2 (ZMod p) p u
  have hdD : (Dz.map (Int.castRingHom (ZMod p))).natDegree ≤ 3 * p - 3 :=
    natDegree_map_le.trans (b12t2_deg_Dz p hp u Dz hD)
  have hdf' : (derivative (Pl2 (ZMod p) u p)).natDegree ≤ 3 * p - 4 :=
    (natDegree_derivative_le _).trans (by omega)
  have hdD' : (derivative (Dz.map (Int.castRingHom (ZMod p)))).natDegree ≤ 3 * p - 4 :=
    (natDegree_derivative_le _).trans (by omega)
  have hM : (elM (ZMod p)).natDegree ≤ 2 := by unfold elM; compute_degree
  have hL : (elL (ZMod p)).natDegree ≤ 2 := by unfold elL; compute_degree
  have hx1 : (X * (3 - X) : (ZMod p)[X]).natDegree ≤ 2 := by compute_degree
  have hx2 : (X * (1 - X ^ 2) : (ZMod p)[X]).natDegree ≤ 3 := by compute_degree
  have hdH6 : (b12t2_H p u Dz).natDegree ≤ 6 * p := by
    unfold b12t2_H
    have t1 := natDegree_mul_le_of_le hx1 (natDegree_pow_le_of_le 2 hdf)
    have t2 := b12t2_nd_sub (natDegree_mul_le_of_le hdf hdD') (natDegree_mul_le_of_le hdf' hdD)
    have t3 := natDegree_mul_le_of_le hx2 t2
    have t4 := b12t2_nd_add t1 t3
    have t5 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hM hL) t4
    exact t5.trans (by omega)
  have hdH0 : ((X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p).natDegree ≤ 6 * p := by
    have t := natDegree_mul_le_of_le (natDegree_mul_le_of_le hx1 hM) hL
    exact (natDegree_pow_le_of_le p t).trans (by omega)
  have hsd : s.natDegree ≤ 6 := by
    have h := (natDegree_sub_le _ _).trans (max_le hdH6 hdH0)
    rw [hs, natDegree_pow] at h
    exact Nat.le_of_mul_le_mul_left (by linarith : p * s.natDegree ≤ p * 6) hp.pos
  obtain ⟨T, hT⟩ : ∃ T : (ZMod p)[X], T = (3 - X) * Pl2 (ZMod p) u p ^ 2
      + (1 - X ^ 2) * (Pl2 (ZMod p) u p * derivative (Dz.map (Int.castRingHom (ZMod p)))
        - derivative (Pl2 (ZMod p) u p) * Dz.map (Int.castRingHom (ZMod p)))
      - (X * elM (ZMod p) * elL (ZMod p)) ^ (p - 1) * (3 - X) ^ p := ⟨_, rfl⟩
  have hST : b12t2_H p u Dz - (X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p
      = X * elM (ZMod p) * elL (ZMod p) * T := by
    have e1 : (X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p
        = (X * elM (ZMod p) * elL (ZMod p)) * ((X * elM (ZMod p) * elL (ZMod p)) ^ (p - 1) * (3 - X) ^ p) := by
      rw [show (X * (3 - X) * elM (ZMod p) * elL (ZMod p))
          = (X * elM (ZMod p) * elL (ZMod p)) * (3 - X) by ring, mul_pow, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hp1]
    rw [e1, hT]
    unfold b12t2_H
    ring
  have hf1 := b12t2_f1 p hp hp5 u hu0
  have hfm1 := b12t2_fm1 p hp hp5 u hK
  have hT1 : T.IsRoot 1 := by
    have h4 : (-4 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero, show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    rw [IsRoot, hT]
    unfold elM elL
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, hf1]
    have e1 : (-4 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h4
    have e2 : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
    linear_combination (-(2 : ZMod p) ^ p) * e1 - e2
  have hTm1 : T.IsRoot (-1) := by
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    rw [IsRoot, hT]
    unfold elM elL
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, hfm1]
    have e1 : (4 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h4
    have e2 : (4 : ZMod p) ^ p = 4 := ZMod.pow_card 4
    linear_combination (-(4 : ZMod p) ^ p) * e1 - e2
  have hd1 : (X - 1 : (ZMod p)[X]) ∣ T := by
    have h := dvd_iff_isRoot.mpr hT1
    rwa [map_one] at h
  have hd2 : (X + 1 : (ZMod p)[X]) ∣ T := by
    have h := dvd_iff_isRoot.mpr hTm1
    rwa [map_neg, map_one, sub_neg_eq_add] at h
  have hd12 : (X - 1 : (ZMod p)[X]) * (X + 1) ∣ T := (b12t2_cop_pm p hp hp5).mul_dvd hd1 hd2
  have hq7S : X * (X - 1) * (X + 1) * elL (ZMod p) * elM (ZMod p) ∣ s ^ p := by
    rw [← hs, hST]
    obtain ⟨T', hT'⟩ := hd12
    exact ⟨T', by rw [hT']; ring⟩
  have h400 : (400 : ZMod p) ≠ 0 := by
    rw [show (400 : ZMod p) = 2 ^ 4 * 5 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h5)
  have hi : C ((400 : ZMod p)⁻¹) * (400 : (ZMod p)[X]) = 1 := by
    rw [← map_ofNat C 400, ← C_mul, inv_mul_cancel₀ h400, C_1]
  have hsep : Separable (X * (X - 1) * (X + 1) * elL (ZMod p) * elM (ZMod p)) := by
    refine ⟨C ((400 : ZMod p)⁻¹) * (-5313 * X ^ 5 - 13893 * X ^ 4 + 25614 * X ^ 3 + 18516 * X ^ 2
        - 13361 * X - 4731),
      C ((400 : ZMod p)⁻¹) * (759 * X ^ 6 + 2310 * X ^ 5 - 5163 * X ^ 4 - 4641 * X ^ 3
        + 4754 * X ^ 2 + 2331 * X - 400), ?_⟩
    unfold elL elM
    simp only [pow_two, derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_one,
      derivative_ofNat]
    linear_combination hi
  have hq7s : X * (X - 1) * (X + 1) * elL (ZMod p) * elM (ZMod p) ∣ s :=
    (hsep.squarefree.dvd_pow_iff_dvd hp.ne_zero).mp hq7S
  have hs0 : s = 0 := by
    by_contra hne
    have h := natDegree_le_of_dvd hq7s hne
    have h7 : (X * (X - 1) * (X + 1) * elL (ZMod p) * elM (ZMod p)).natDegree = 7 := by
      rw [show X * (X - 1) * (X + 1) * elL (ZMod p) * elM (ZMod p)
          = X ^ 7 + 3 * X ^ 6 - 7 * X ^ 5 - 6 * X ^ 4 + 7 * X ^ 3 + 3 * X ^ 2 - X by
        unfold elL elM; ring]
      compute_degree!
    omega
  rw [hs0, zero_pow hp.ne_zero] at hs
  exact sub_eq_zero.mp hs
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def b12t2_T (p : ℕ) (u : ℕ → ℤ) (Dz : ℤ[X]) : (ZMod p)[X] :=
  ((1 - X ^ 2) * elL (ZMod p)) ^ p * Dz.map (Int.castRingHom (ZMod p))
    - (-(2 * Psp p * (1 - X) ^ p - Psm p * (1 + X) ^ p) * elL (ZMod p) ^ p * Pl2 (ZMod p) u p
      + (X * (3 - X)) ^ p * ((2 * Psm p * (1 + X) ^ p - 2 * Psp p * (1 - X) ^ p) * Pl2 (ZMod p) u p
        + (1 - X ^ 2) ^ p * Ql2 (ZMod p) p u))
set_option maxHeartbeats 4000000 in
theorem b12t2_ident (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1) (Dz : ℤ[X]) :
    X * (1 - X ^ 2) * elM (ZMod p) * elL (ZMod p)
        * (Pl2 (ZMod p) u p * derivative (b12t2_T p u Dz)
          - derivative (Pl2 (ZMod p) u p) * b12t2_T p u Dz)
      = ((1 - X ^ 2) * elL (ZMod p)) ^ p
        * (b12t2_H p u Dz - (X * (3 - X) * elM (ZMod p) * elL (ZMod p)) ^ p) := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have w1 := wr1 p hp hp5 u hu0 hu1 hur hup1z
  have dPp := Psp_der p hp
  have dPm := Psm_der p hp hp2
  have ha := av_frob_a p
  have hb := av_frob_b p
  have hL := av_frob_L p
  have h3 : (3 - X : (ZMod p)[X]) ^ p = 3 - X ^ p := by
    rw [← ZMod.expand_card (3 - X : (ZMod p)[X])]; simp only [map_sub, map_ofNat, expand_X]
  have h1X : (1 - X ^ 2 : (ZMod p)[X]) ^ p = 1 - (X ^ p) ^ 2 := by
    rw [← ZMod.expand_card (1 - X ^ 2 : (ZMod p)[X])]; simp only [map_sub, map_one, map_pow, expand_X]
  have ra : (1 - X : (ZMod p)[X]) * (1 - X) ^ (p - 1) = 1 - X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, ha]
  have rb : (1 + X : (ZMod p)[X]) * (1 + X) ^ (p - 1) = 1 + X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hb]
  have rx : (X : (ZMod p)[X]) * X ^ (p - 1) = X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
  have hW : elM (ZMod p) * elL (ZMod p) ^ 2 * (elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1)
      = elM (ZMod p) ^ p * (elL (ZMod p) ^ p) ^ 2 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 p]
  rw [hL] at hW
  unfold b12t2_T b12t2_H
  simp only [derivative_mul, derivative_sub, derivative_add, derivative_neg, derivative_ofNat,
    av_der_pow_p, dPp, dPm, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  rw [mul_pow (1 - X ^ 2) (elL (ZMod p)), mul_pow (X * (3 - X) * elM (ZMod p)) (elL (ZMod p)),
    mul_pow (X * (3 - X)) (elM (ZMod p)), mul_pow X (3 - X)]
  rw [ha, hb, hL, h3, h1X]
  generalize (X : (ZMod p)[X]) ^ (p - 1) = x1 at rx ⊢
  generalize (1 - X : (ZMod p)[X]) ^ (p - 1) = a1 at ra ⊢
  generalize (1 + X : (ZMod p)[X]) ^ (p - 1) = b1 at rb ⊢
  generalize (elM (ZMod p) * elL (ZMod p) ^ 2) ^ (p - 1) = W1 at w1 hW ⊢
  generalize elM (ZMod p) ^ p = Mp at hW ⊢
  generalize (X : (ZMod p)[X]) ^ p = κ at ra rb rx hW ⊢
  simp only [elL, elM] at w1 hW ⊢
  linear_combination (-κ * (κ - 3) * (κ - 1) * (κ + 1) * (X ^ 2 - X - 1) * (X ^ 2 + 4 * X - 1))  *  w1 + (-κ * (κ - 3) * (κ - 1) * (κ + 1))  *  hW + (-3 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 3 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ + X ^ 6 * Pl2 (ZMod p) u p ^ 2 - 12 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 4 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 12 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ + 4 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 + 9 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 3 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 9 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ - 3 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 + 27 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 9 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 27 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ - 9 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 + 6 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 2 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 6 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ - 2 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 - 3 * X * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - X * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 3 * X * Pl2 (ZMod p) u p ^ 2 * κ + X * Pl2 (ZMod p) u p ^ 2)  *  ra + (-4 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 2 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 4 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ - 2 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 - 8 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 4 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 8 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ - 4 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 + 36 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 18 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 36 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ + 18 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 - 12 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 6 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 12 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ - 6 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 - 16 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 8 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 16 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ - 8 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 + 4 * X * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 2 * X * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 4 * X * Pl2 (ZMod p) u p ^ 2 * κ + 2 * X * Pl2 (ZMod p) u p ^ 2)  *  rb + (X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 3 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - X ^ 6 * Pl2 (ZMod p) u p ^ 2 * κ + 3 * X ^ 6 * Pl2 (ZMod p) u p ^ 2 + 3 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 9 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 3 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 * κ + 9 * X ^ 5 * Pl2 (ZMod p) u p ^ 2 - 7 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 21 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 7 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 * κ - 21 * X ^ 4 * Pl2 (ZMod p) u p ^ 2 - 6 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 18 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + 6 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 * κ - 18 * X ^ 3 * Pl2 (ZMod p) u p ^ 2 + 7 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 21 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 7 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 * κ + 21 * X ^ 2 * Pl2 (ZMod p) u p ^ 2 + 3 * X * Pl2 (ZMod p) u p ^ 2 * κ ^ 3 - 9 * X * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 - 3 * X * Pl2 (ZMod p) u p ^ 2 * κ + 9 * X * Pl2 (ZMod p) u p ^ 2 - Pl2 (ZMod p) u p ^ 2 * κ ^ 3 + 3 * Pl2 (ZMod p) u p ^ 2 * κ ^ 2 + Pl2 (ZMod p) u p ^ 2 * κ - 3 * Pl2 (ZMod p) u p ^ 2)  *  rx
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
lemma b12t2_cop_root (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (a : ZMod p) (h : eval a f ≠ 0) :
    IsCoprime (X - C a) f :=
  (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (fun hd => h (dvd_iff_isRoot.mp hd))
lemma b12t2_lead_f (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ)
    (hK : ((u (p - 1) : ℤ) : ZMod p) = 1) :
    (Pl2 (ZMod p) u p).coeff (3 * p - 3) = 1 := by
  haveI := Fact.mk hp
  unfold Pl2
  rw [finsetSum_coeff, Finset.sum_eq_single (p - 1)]
  · rw [Nat.sub_self, mul_zero, pow_zero, mul_one]
    have e : (1 - X : (ZMod p)[X]) ^ (2 * (p - 1)) = (X - C 1) ^ (2 * (p - 1)) := by
      rw [pow_mul, pow_mul, map_one]; congr 1; ring
    rw [e, show (((u (p - 1) : ℤ) : (ZMod p)[X])) = C ((u (p - 1) : ℤ) : ZMod p) by simp, hK, C_1,
      one_mul, coeff_X_pow_mul', if_pos (by omega), show 3 * p - 3 - (p - 1) = 2 * (p - 1) by omega]
    have hm := (monic_X_sub_C (1 : ZMod p)).pow (2 * (p - 1))
    have hd : ((X - C (1 : ZMod p)) ^ (2 * (p - 1))).natDegree = 2 * (p - 1) := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have h3 := hm.coeff_natDegree
    rw [hd] at h3
    simpa only [C_1, map_one] using h3
  · intro n hn hne
    have hn' := Finset.mem_range.mp hn
    apply coeff_eq_zero_of_natDegree_lt
    exact (deg_term2 _ _ _ _).trans_lt (by omega)
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
lemma b12t2_PsZ_m1 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : eval (-1) (PsZ p) = 0 := by
  have h := congrArg (eval (-1)) (PsZ_spec p hp)
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_one, eval_X] at h
  rw [show (1 + -1 : ℤ) = 0 by norm_num, zero_pow hp.ne_zero, (hp.odd_of_ne_two hp2).neg_one_pow] at h
  have hp0 : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hp0
lemma b12t2_Psp_m1 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : eval (-1) (Psp p) = 0 := by
  unfold Psp
  have h := eval_intCast_map (Int.castRingHom (ZMod p)) (PsZ p) (-1)
  push_cast at h
  rw [h, b12t2_PsZ_m1 p hp hp2, map_zero]
lemma b12t2_Psm_1 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : eval 1 (Psm p) = 0 := by
  unfold Psm
  rw [eval_comp, eval_neg, eval_X, b12t2_Psp_m1 p hp hp2]
lemma b12t2_eval0_Pl1 (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) :
    eval 0 (Pl1 ℤ u p) = 1 := by
  unfold Pl1
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp [hu0]
  · intro n _ hn
    simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h
lemma b12t2_eval0_Pl2 (p : ℕ) (hp : p.Prime) (u : ℕ → ℤ) (hu0 : u 0 = 1) :
    eval 0 (Pl2 ℤ u p) = 1 := by
  unfold Pl2
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp [hu0]
  · intro n _ hn
    simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h
set_option maxHeartbeats 2000000 in
theorem b12t2_law (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (Dz : ℤ[X]) (hD : Pl1 ℤ u p = Pl2 ℤ u p + C ((p : ℕ) : ℤ) * Dz) :
    b12t2_T p u Dz = 0 := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hp1 : 1 ≤ p := hp.one_le
  have hK := au_hK p u hup1z
  have h2 := b12t2_two_ne p hp hp5
  have h5 := b12t2_five_ne p hp hp5
  have hI := b12t2_ident p hp hp5 u hu0 hu1 hur hup1z Dz
  rw [b12t2_H_eq p hp hp5 u hu0 hu1 hur hup1z Dz hD, sub_self, mul_zero] at hI
  have hM0 : elM (ZMod p) ≠ 0 := by
    intro h; have h1 := congrArg (eval 0) h; unfold elM at h1; simp at h1
  have hL0 : elL (ZMod p) ≠ 0 := by
    intro h; have h1 := congrArg (eval 0) h; unfold elL at h1; simp at h1
  have hX2 : (1 - X ^ 2 : (ZMod p)[X]) ≠ 0 := by
    intro h; have h1 := congrArg (eval 0) h; simp at h1
  have hder : Pl2 (ZMod p) u p * derivative (b12t2_T p u Dz)
      = derivative (Pl2 (ZMod p) u p) * b12t2_T p u Dz := by
    have h := (mul_eq_zero.mp hI).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero hX2) hM0) hL0)
    exact sub_eq_zero.mp h
  set f := Pl2 (ZMod p) u p with hfdef
  set T := b12t2_T p u Dz with hTdef
  have hf1 : eval 1 f = 1 := b12t2_f1 p hp hp5 u hu0
  have hfne : f ≠ 0 := by
    intro h; rw [h, eval_zero] at hf1; exact zero_ne_one hf1
  have hd : derivative (T * f ^ (p - 1)) = 0 := by
    rw [derivative_mul, derivative_pow]
    have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hc, map_neg, map_one, show p - 1 - 1 = p - 2 by omega,
      show f ^ (p - 1) = f ^ (p - 2) * f by rw [← pow_succ]; congr 1; omega]
    linear_combination f ^ (p - 2) * hder
  have hcV : T * f ^ (p - 1) = (contract p (T * f ^ (p - 1))) ^ p := by
    have e := expand_contract p hd hp.ne_zero
    rw [ZMod.expand_card] at e
    exact e.symm
  obtain ⟨R, hR⟩ : f ∣ contract p (T * f ^ (p - 1)) := by
    have hsq : Squarefree f := Polynomial.Separable.squarefree (au_sep p hp hp5 u hu0 hu1 hur hup1z)
    rw [← hsq.dvd_pow_iff_dvd hp.ne_zero, ← hcV]
    exact dvd_mul_of_dvd_right (dvd_pow_self f (by omega)) T
  have hTR : T = f * R ^ p := by
    rw [hR, mul_pow] at hcV
    have e : f ^ p = f ^ (p - 1) * f := by rw [← pow_succ]; congr 1; omega
    rw [e] at hcV
    apply mul_right_cancel₀ (pow_ne_zero (p - 1) hfne)
    linear_combination hcV
  have hdf : f.natDegree ≤ 3 * p - 3 := b12t2_deg_Pl2 (ZMod p) p u
  have hdf3 : f.natDegree = 3 * p - 3 := by
    apply le_antisymm hdf
    apply le_natDegree_of_ne_zero
    have hl : f.coeff (3 * p - 3) = 1 := b12t2_lead_f p hp hp5 u hK
    rw [hl]; exact one_ne_zero
  have hdD : (Dz.map (Int.castRingHom (ZMod p))).natDegree ≤ 3 * p - 3 :=
    natDegree_map_le.trans (b12t2_deg_Dz p hp u Dz hD)
  have hdPs : (Psp p).natDegree ≤ p := by
    unfold Psp
    refine natDegree_map_le.trans ?_
    unfold PsZ
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hdPm : (Psm p).natDegree ≤ p := by
    unfold Psm
    have : (-X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hdPs this).trans (by omega))
  have hdQ : (Ql2 (ZMod p) p u).natDegree ≤ 3 * p - 3 := by
    unfold Ql2
    apply natDegree_sum_le_of_forall_le
    intro n hn
    have hn' := Finset.mem_range.mp hn
    exact (deg_term2 _ _ _ _).trans (by omega)
  have ha1 : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree
  have hb1 : (1 + X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree
  have hL2 : (elL (ZMod p)).natDegree ≤ 2 := by unfold elL; compute_degree
  have hx2 : (1 - X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 := by compute_degree
  have hk2 : (X * (3 - X) : (ZMod p)[X]).natDegree ≤ 2 := by compute_degree
  have h2d : (2 : (ZMod p)[X]).natDegree ≤ 0 := by compute_degree
  have hdT : T.natDegree ≤ 7 * p - 3 := by
    rw [hTdef]
    unfold b12t2_T
    have t1 := natDegree_mul_le_of_le (natDegree_pow_le_of_le p (natDegree_mul_le_of_le hx2 hL2)) hdD
    have s1 := b12t2_nd_sub
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (h2d)
        hdPs) (natDegree_pow_le_of_le p ha1))
      (natDegree_mul_le_of_le hdPm (natDegree_pow_le_of_le p hb1))
    have t2 := natDegree_mul_le_of_le (natDegree_mul_le_of_le ((natDegree_neg _).trans_le s1)
      (natDegree_pow_le_of_le p hL2)) hdf
    have s2 := b12t2_nd_sub
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (h2d)
        hdPm) (natDegree_pow_le_of_le p hb1))
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (h2d)
        hdPs) (natDegree_pow_le_of_le p ha1))
    have t3 := b12t2_nd_add (natDegree_mul_le_of_le s2 hdf)
      (natDegree_mul_le_of_le (natDegree_pow_le_of_le p hx2) hdQ)
    have t4 := natDegree_mul_le_of_le (natDegree_pow_le_of_le p hk2) t3
    have t5 := b12t2_nd_sub t1 (b12t2_nd_add t2 t4)
    exact t5.trans (by omega)
  have hDz0 : eval 0 Dz = 0 := by
    have h := congrArg (eval 0) hD
    rw [eval_add, eval_mul, eval_C, b12t2_eval0_Pl1 p hp u hu0, b12t2_eval0_Pl2 p hp u hu0] at h
    have hp0 : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hp0
  have hT0 : eval 0 T = 0 := by
    rw [hTdef]
    unfold b12t2_T
    have hD0 : eval 0 (Dz.map (Int.castRingHom (ZMod p))) = 0 := by
      rw [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, hDz0, map_zero]
    simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_pow, eval_X, eval_one, eval_ofNat, hD0,
      au_Psp0, au_Psm0]
    simp [zero_pow hp.ne_zero]
  have hT1 : eval 1 T = 0 := by
    rw [hTdef]
    unfold b12t2_T
    simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_pow, eval_X, eval_one, eval_ofNat,
      b12t2_Psm_1 p hp hp2, sub_self, one_pow]
    simp [zero_pow hp.ne_zero]
  have hTm1 : eval (-1) T = 0 := by
    rw [hTdef]
    unfold b12t2_T
    simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_pow, eval_X, eval_one, eval_ofNat,
      b12t2_Psp_m1 p hp hp2]
    simp [zero_pow hp.ne_zero]
  have hV := tlaw p hp hp5 u hu0 hu1 hur hup hu2p hup1z
  have hLB : elL (ZMod p) ∣ (2 * Psm p * (1 + X) ^ p - 2 * Psp p * (1 - X) ^ p) * f
      + (1 - X ^ 2) ^ p * Ql2 (ZMod p) p u := by
    rw [hfdef]
    have hcop : IsCoprime (elL (ZMod p)) (2 * elM (ZMod p) ^ p) := by
      have h25 : (5 : ZMod p) ≠ 0 := h5
      have hLM : IsCoprime (elL (ZMod p)) (elM (ZMod p)) := by
        refine ⟨C (5 : ZMod p)⁻¹ * (1 - X), C (5 : ZMod p)⁻¹ * (X + 4), ?_⟩
        have hi : C ((5 : ZMod p)⁻¹) * (5 : (ZMod p)[X]) = 1 := by
          rw [← map_ofNat C 5, ← C_mul, inv_mul_cancel₀ h25, C_1]
        unfold elL elM
        linear_combination hi
      have h2u : IsCoprime (elL (ZMod p)) 2 := by
        refine ⟨0, C (2 : ZMod p)⁻¹, ?_⟩
        rw [zero_mul, zero_add, ← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ h2, C_1]
      exact h2u.mul_right (hLM.pow_right)
    apply hcop.dvd_of_dvd_mul_left
    unfold Vp at hV
    refine ⟨(Psp p * (1 - X) ^ p - Psm p * (1 + X) ^ p) * Pl2 (ZMod p) u p * elL (ZMod p) ^ (p - 1)
      + ((1 - X) * (1 + X)) ^ p * Ql1 (ZMod p) p u * elL (ZMod p) ^ (p - 1), ?_⟩
    have e : elL (ZMod p) ^ p = elL (ZMod p) * elL (ZMod p) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    rw [e] at hV
    rw [show (1 - X ^ 2 : (ZMod p)[X]) = (1 - X) * (1 + X) by ring]
    linear_combination hV
  obtain ⟨B', hB'⟩ := hLB
  have hLT : elL (ZMod p) ∣ T := by
    rw [hTdef]
    unfold b12t2_T
    have e : elL (ZMod p) ^ p = elL (ZMod p) * elL (ZMod p) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    rw [← hfdef, hB', mul_pow, e]
    exact ⟨(1 - X ^ 2) ^ p * elL (ZMod p) ^ (p - 1) * Dz.map (Int.castRingHom (ZMod p))
      + (2 * Psp p * (1 - X) ^ p - Psm p * (1 + X) ^ p) * elL (ZMod p) ^ (p - 1) * f
      - (X * (3 - X)) ^ p * B', by ring⟩
  have hXT : X ∣ T := by
    have h := dvd_iff_isRoot.mpr hT0; rwa [map_zero, sub_zero] at h
  have h1T : (X - 1 : (ZMod p)[X]) ∣ T := by
    have h := dvd_iff_isRoot.mpr hT1; rwa [map_one] at h
  have hm1T : (X + 1 : (ZMod p)[X]) ∣ T := by
    have h := dvd_iff_isRoot.mpr hTm1; rwa [map_neg, map_one, sub_neg_eq_add] at h
  have c1 : IsCoprime (X : (ZMod p)[X]) (X - 1) := ⟨1, -1, by ring⟩
  have c2 : IsCoprime (X * (X - 1) : (ZMod p)[X]) (X + 1) := by
    refine ⟨C (2 : ZMod p)⁻¹, -C (2 : ZMod p)⁻¹ * (X - 2), ?_⟩
    have hi : C ((2 : ZMod p)⁻¹) * (2 : (ZMod p)[X]) = 1 := by
      rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ h2, C_1]
    linear_combination hi
  have c3 : IsCoprime (X * (X - 1) * (X + 1) : (ZMod p)[X]) (elL (ZMod p)) := by
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    refine ⟨C (4 : ZMod p)⁻¹ * (-4 * X - 17), C (4 : ZMod p)⁻¹ * (-4 * X ^ 2 - X + 4), ?_⟩
    have hi : C ((4 : ZMod p)⁻¹) * (4 : (ZMod p)[X]) = 1 := by
      rw [← map_ofNat C 4, ← C_mul, inv_mul_cancel₀ h4, C_1]
    unfold elL
    linear_combination hi
  have hq5T : X * (X - 1) * (X + 1) * elL (ZMod p) ∣ T :=
    c3.mul_dvd (c2.mul_dvd (c1.mul_dvd hXT h1T) hm1T) hLT
  have hfm1 : eval (-1) f = 1 := b12t2_fm1 p hp hp5 u hK
  have hf0 : eval 0 f = 1 := au_f0 p hp u hu0
  have e1 : IsCoprime (X : (ZMod p)[X]) f := by
    have h := b12t2_cop_root p f 0 (by rw [hf0]; exact one_ne_zero)
    rwa [map_zero, sub_zero] at h
  have e2 : IsCoprime (X - 1 : (ZMod p)[X]) f := by
    have h := b12t2_cop_root p f 1 (by rw [hf1]; exact one_ne_zero)
    rwa [map_one] at h
  have e3 : IsCoprime (X + 1 : (ZMod p)[X]) f := by
    have h := b12t2_cop_root p f (-1) (by rw [hfm1]; exact one_ne_zero)
    rwa [map_neg, map_one, sub_neg_eq_add] at h
  have e4 : IsCoprime (elL (ZMod p)) f := (au_cop_L p hp hp5 u hu0 hu1 hur hK).symm
  have hq5f : IsCoprime (X * (X - 1) * (X + 1) * elL (ZMod p)) f :=
    (((e1.mul_left e2).mul_left e3).mul_left e4)
  have hq5R : X * (X - 1) * (X + 1) * elL (ZMod p) ∣ R ^ p := by
    rw [hTR] at hq5T
    exact hq5f.dvd_of_dvd_mul_left hq5T
  have h80 : (80 : ZMod p) ≠ 0 := by
    rw [show (80 : ZMod p) = 2 ^ 4 * 5 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h5
  have hi80 : C ((80 : ZMod p)⁻¹) * (80 : (ZMod p)[X]) = 1 := by
    rw [← map_ofNat C 80, ← C_mul, inv_mul_cancel₀ h80, C_1]
  have hsep : Separable (X * (X - 1) * (X + 1) * elL (ZMod p)) := by
    refine ⟨C ((80 : ZMod p)⁻¹) * (815 * X ^ 3 + 2703 * X ^ 2 - 639 * X - 1301),
      C ((80 : ZMod p)⁻¹) * (-163 * X ^ 4 - 671 * X ^ 3 + 243 * X ^ 2 + 661 * X - 80), ?_⟩
    unfold elL
    simp only [pow_two, derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_one,
      derivative_ofNat]
    linear_combination hi80
  have hq5r : X * (X - 1) * (X + 1) * elL (ZMod p) ∣ R :=
    (hsep.squarefree.dvd_pow_iff_dvd hp.ne_zero).mp hq5R
  have hR0 : R = 0 := by
    by_contra hne
    have hRd : R.natDegree ≤ 4 := by
      have h := hdT
      rw [hTR, natDegree_mul hfne (pow_ne_zero p hne), natDegree_pow, hdf3] at h
      have h' : p * R.natDegree ≤ p * 4 := by omega
      exact Nat.le_of_mul_le_mul_left h' hp.pos
    have h := natDegree_le_of_dvd hq5r hne
    have h5' : (X * (X - 1) * (X + 1) * elL (ZMod p)).natDegree = 5 := by
      rw [show X * (X - 1) * (X + 1) * elL (ZMod p)
          = -X ^ 5 - 4 * X ^ 4 + 2 * X ^ 3 + 4 * X ^ 2 - X by unfold elL; ring]
      compute_degree!
    omega
  rw [hTR, hR0, zero_pow hp.ne_zero, mul_zero]
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def mfr {A : Type*} [CommRing A] (σ : A →+* A) (p : ℕ) (u : ℕ → ℤ) (x : A) : A :=
  Fe u p x * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * Te p u x
lemma ax_modp {A : Type*} [CommRing A] (P : A) (hpp : P ^ 2 = 0) (x : A)
    (h : Ideal.Quotient.mk (Ideal.span {P}) x = 0) : P * x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨c, rfl⟩ := h
  linear_combination c * hpp
lemma ax_inv {A : Type*} [CommRing A] (P u e j s : A) (hpp : P ^ 2 = 0) (hj : j * u = 1)
    (hs : s * (u - P * e) = 1) : s = j + P * j ^ 2 * e := by
  linear_combination (-s - P * e * j * s) * hj + (j + P * e * j ^ 2) * hs + (e ^ 2 * j ^ 2 * s) * hpp
lemma ax_lift {A : Type*} [CommRing A] (p : ℕ) (g : ℤ[X])
    (hg : g.map (Int.castRingHom (ZMod p)) = 0) (x : A) : ∃ c : A, ev x g = ((p : ℕ) : A) * c := by
  have h : g ∈ RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom]
    exact hg
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at h
  obtain ⟨q, rfl⟩ := h
  exact ⟨ev x q, by rw [map_mul, ev_C, Int.cast_natCast]⟩
lemma ax_Ql2_map {S : Type*} [CommRing S] (p : ℕ) (u : ℕ → ℤ) :
    (Ql2 ℤ p u).map (Int.castRingHom S) = Ql2 S p u := by
  unfold Ql2
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_intCast]
lemma ax_Ql1_map {S : Type*} [CommRing S] (p : ℕ) (u : ℕ → ℤ) :
    (Ql1 ℤ p u).map (Int.castRingHom S) = Ql1 S p u := by
  unfold Ql1
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_intCast]
noncomputable def ax_VZ (p : ℕ) (u : ℕ → ℤ) : ℤ[X] :=
  2 * (1 + X - X ^ 2) ^ p * ((2 * (PsZ p).comp (-X) * (1 + X) ^ p - 2 * PsZ p * (1 - X) ^ p)
        * Pl2 ℤ u p + ((1 - X) * (1 + X)) ^ p * Ql2 ℤ p u)
    - (1 - 4 * X - X ^ 2) ^ p * ((PsZ p * (1 - X) ^ p - (PsZ p).comp (-X) * (1 + X) ^ p) * Pl2 ℤ u p
      + ((1 - X) * (1 + X)) ^ p * Ql1 ℤ p u)
lemma ax_VZ_map (p : ℕ) (u : ℕ → ℤ) : (ax_VZ p u).map (Int.castRingHom (ZMod p)) = Vp p u := by
  unfold ax_VZ Vp Psm Psp elM elL
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_neg, Polynomial.map_comp,
    Polynomial.map_ofNat, Pl2_map, ax_Ql2_map, ax_Ql1_map]
lemma ax_Te_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : ℕ) (u : ℕ → ℤ) (x : A) :
    φ (Te p u x) = Te p u (φ x) := by
  unfold Te
  simp only [map_sum, map_mul, map_intCast, map_pow]
set_option maxHeartbeats 2000000 in
lemma ax_q {Q : Type*} [CommRing Q] (K j m dl sp sn f2 h2 g1 : Q)
    (hj : j * (1 + K) = 1) (hm : m * (1 - K) = 1)
    (hV : 2 * (1 + K - K ^ 2) * ((2 * sn * (1 + K) - 2 * sp * (1 - K)) * f2 + (1 - K) * (1 + K) * h2)
        - (1 - 4 * K - K ^ 2) * ((sp * (1 - K) - sn * (1 + K)) * f2 + (1 - K) * (1 + K) * g1) = 0) :
    2 * (1 + K - K ^ 2) * (K ^ 2 * (1 + K) * m) * (f2 * (-2*K^3*dl*j^3 - 2*K^3*j^3*sp + 4*K^2*dl*j^3 + 3*K^2*dl*j^2 + 4*K^2*j^3*sp - 2*K^2*j^2*sn - 2*K*dl*j^3 - 4*K*dl*j^2 - 2*K*j^3*sp + 2*K*j^2*sn + dl*j^2) + (K * (1 - K) ^ 2 * j ^ 2) * h2)
      - (1 - 4 * K - K ^ 2) * (K * (1 - K) ^ 2 * j ^ 2) * (f2 * (K^3*dl*m^2 - K^3*m^2*sn + K^2*dl*m^2 + 3*K^2*dl*m - K^2*m^2*sn + K^2*m*sp + 2*K*dl*m) + (K ^ 2 * (1 + K) * m) * g1) = 0 := by
  linear_combination (K^3*j^3*m^2*(1 - K)^2*(K + 1)) * hV
    + (-K^10*dl*f2*j^2*m^4 + K^10*f2*j^2*m^4*sn - K^10*g1*j^2*m^3 + 2*K^10*h2*j^2*m^3 - K^9*dl*f2*j^2*m^4 + 3*K^9*dl*f2*j^2*m^3 + K^9*f2*j^2*m^4*sn - 4*K^9*f2*j^2*m^3*sn - K^9*f2*j^2*m^3*sp - K^9*g1*j^2*m^3 - 8*K^9*h2*j^2*m^3 + 11*K^8*dl*f2*j^2*m^4 - 22*K^8*dl*f2*j^2*m^3 - 11*K^8*f2*j^2*m^4*sn + 12*K^8*f2*j^2*m^3*sn + 11*K^8*g1*j^2*m^3 + 8*K^8*h2*j^2*m^3 - 13*K^7*dl*f2*j^2*m^4 + 45*K^7*dl*f2*j^2*m^3 + 13*K^7*f2*j^2*m^4*sn - 4*K^7*f2*j^2*m^3*sn + 11*K^7*f2*j^2*m^3*sp - 13*K^7*g1*j^2*m^3 + 6*K^7*h2*j^2*m^3 - 3*K^6*dl*f2*j^2*m^4 - 28*K^6*dl*f2*j^2*m^3 + 3*K^6*f2*j^2*m^4*sn - 16*K^6*f2*j^2*m^3*sn - 24*K^6*f2*j^2*m^3*sp - 3*K^6*g1*j^2*m^3 - 14*K^6*h2*j^2*m^3 + 13*K^5*dl*f2*j^2*m^4 - 11*K^5*dl*f2*j^2*m^3 - 13*K^5*f2*j^2*m^4*sn + 12*K^5*f2*j^2*m^3*sn + 21*K^5*f2*j^2*m^3*sp + 13*K^5*g1*j^2*m^3 + 4*K^5*h2*j^2*m^3 - 7*K^4*dl*f2*j^2*m^4 + 18*K^4*dl*f2*j^2*m^3 + 7*K^4*f2*j^2*m^4*sn + 4*K^4*f2*j^2*m^3*sn - 8*K^4*f2*j^2*m^3*sp - 7*K^4*g1*j^2*m^3 + 4*K^4*h2*j^2*m^3 + K^3*dl*f2*j^2*m^4 - 5*K^3*dl*f2*j^2*m^3 - K^3*f2*j^2*m^4*sn - 4*K^3*f2*j^2*m^3*sn + K^3*f2*j^2*m^3*sp + K^3*g1*j^2*m^3 - 2*K^3*h2*j^2*m^3) * hj
    + (-K^10*dl*f2*j^3*m^3 + K^10*f2*j^3*m^3*sn - K^10*g1*j^3*m^2 + 2*K^10*h2*j^3*m^2 - 3*K^9*dl*f2*j^3*m^3 + 4*K^9*dl*f2*j^3*m^2 + K^9*dl*f2*j^2*m^3 + 3*K^9*f2*j^3*m^3*sn - 5*K^9*f2*j^3*m^2*sn - K^9*f2*j^3*m^2*sp - K^9*f2*j^2*m^3*sn - 3*K^9*g1*j^3*m^2 + K^9*g1*j^2*m^2 - 4*K^9*h2*j^3*m^2 - 2*K^9*h2*j^2*m^2 + 7*K^8*dl*f2*j^3*m^3 - 12*K^8*dl*f2*j^3*m^2 - 4*K^8*dl*f2*j^3*m + 2*K^8*dl*f2*j^2*m^3 - 4*K^8*dl*f2*j^2*m^2 - 7*K^8*f2*j^3*m^3*sn - 2*K^8*f2*j^3*m^2*sp - 4*K^8*f2*j^3*m*sp - 2*K^8*f2*j^2*m^3*sn + 5*K^8*f2*j^2*m^2*sn + K^8*f2*j^2*m^2*sp + 7*K^8*g1*j^3*m^2 + 2*K^8*g1*j^2*m^2 - K^8*g1*j^2*m - 4*K^8*h2*j^3*m^2 + 6*K^8*h2*j^2*m^2 + 2*K^8*h2*j^2*m + 5*K^7*dl*f2*j^3*m^3 + 4*K^7*dl*f2*j^3*m^2 + 8*K^7*dl*f2*j^3*m - 9*K^7*dl*f2*j^2*m^3 + 16*K^7*dl*f2*j^2*m^2 + 3*K^7*dl*f2*j^2*m - 5*K^7*f2*j^3*m^3*sn + 15*K^7*f2*j^3*m^2*sn + 9*K^7*f2*j^3*m^2*sp + 8*K^7*f2*j^3*m*sp + 9*K^7*f2*j^2*m^3*sn - 5*K^7*f2*j^2*m^2*sn + K^7*f2*j^2*m^2*sp - 4*K^7*f2*j^2*m*sn - K^7*f2*j^2*m*sp + 5*K^7*g1*j^3*m^2 - 9*K^7*g1*j^2*m^2 - 3*K^7*g1*j^2*m + 10*K^7*h2*j^3*m^2 - 2*K^7*h2*j^2*m^2 - 4*K^7*h2*j^2*m - 11*K^6*dl*f2*j^3*m^3 + 16*K^6*dl*f2*j^3*m^2 + 4*K^6*dl*f2*j^3*m + 4*K^6*dl*f2*j^2*m^3 - 20*K^6*dl*f2*j^2*m^2 - 16*K^6*dl*f2*j^2*m + 11*K^6*f2*j^3*m^3*sn - 4*K^6*f2*j^3*m^2*sp + 4*K^6*f2*j^3*m*sp - 4*K^6*f2*j^2*m^3*sn - 10*K^6*f2*j^2*m^2*sn - 10*K^6*f2*j^2*m^2*sp + 4*K^6*f2*j^2*m*sn - 2*K^6*f2*j^2*m*sp - 11*K^6*g1*j^3*m^2 + 4*K^6*g1*j^2*m^2 + 6*K^6*g1*j^2*m + 2*K^6*h2*j^3*m^2 - 8*K^6*h2*j^2*m^2 - 2*K^6*h2*j^2*m - K^5*dl*f2*j^3*m^3 - 12*K^5*dl*f2*j^3*m^2 - 12*K^5*dl*f2*j^3*m + 7*K^5*dl*f2*j^2*m^3 + 4*K^5*dl*f2*j^2*m^2 + 10*K^5*dl*f2*j^2*m + K^5*f2*j^3*m^3*sn - 15*K^5*f2*j^3*m^2*sn - 7*K^5*f2*j^3*m^2*sp - 12*K^5*f2*j^3*m*sp - 7*K^5*f2*j^2*m^3*sn + 10*K^5*f2*j^2*m^2*sn + 14*K^5*f2*j^2*m^2*sp + 8*K^5*f2*j^2*m*sn + 8*K^5*f2*j^2*m*sp - K^5*g1*j^3*m^2 + 7*K^5*g1*j^2*m^2 + 2*K^5*g1*j^2*m - 8*K^5*h2*j^3*m^2 + 6*K^5*h2*j^2*m^2 + 6*K^5*h2*j^2*m + 5*K^4*dl*f2*j^3*m^3 - 4*K^4*dl*f2*j^3*m^2 - 6*K^4*dl*f2*j^2*m^3 + 8*K^4*dl*f2*j^2*m^2 + 8*K^4*dl*f2*j^2*m - 5*K^4*f2*j^3*m^3*sn + 6*K^4*f2*j^3*m^2*sp + 6*K^4*f2*j^2*m^3*sn + 5*K^4*f2*j^2*m^2*sn - 7*K^4*f2*j^2*m^2*sp - 4*K^4*f2*j^2*m*sn - 6*K^4*f2*j^2*m*sp + 5*K^4*g1*j^3*m^2 - 6*K^4*g1*j^2*m^2 - 5*K^4*g1*j^2*m + 2*K^4*h2*j^2*m^2 - K^3*dl*f2*j^3*m^3 + 4*K^3*dl*f2*j^3*m^2 + 4*K^3*dl*f2*j^3*m + K^3*dl*f2*j^2*m^3 - 4*K^3*dl*f2*j^2*m^2 - 5*K^3*dl*f2*j^2*m + K^3*f2*j^3*m^3*sn + 5*K^3*f2*j^3*m^2*sn - K^3*f2*j^3*m^2*sp + 4*K^3*f2*j^3*m*sp - K^3*f2*j^2*m^3*sn - 5*K^3*f2*j^2*m^2*sn + K^3*f2*j^2*m^2*sp - 4*K^3*f2*j^2*m*sn + K^3*f2*j^2*m*sp - K^3*g1*j^3*m^2 + K^3*g1*j^2*m^2 + K^3*g1*j^2*m + 2*K^3*h2*j^3*m^2 - 2*K^3*h2*j^2*m^2 - 2*K^3*h2*j^2*m) * hm
set_option maxHeartbeats 2000000 in
lemma ax_core {A : Type*} [CommRing A] (P K ap bp j m si sm dl sp sn f1 f2 h2 g1 c1 c2 Lp Mp lL lM : A)
    (hpp : P ^ 2 = 0) (hap : ap = 1 - K + P * sn) (hbp : bp = 1 + K + P * sp)
    (hj : j * bp = 1) (hm : m * ap = 1)
    (hsi : si * (1 + (K - P * dl)) = 1) (hsm : sm * (1 - (K - P * dl)) = 1)
    (hf1 : f1 = f2 + P * c1) (hL : Lp = 1 - 4 * K - K ^ 2 + P * lL) (hM : Mp = 1 + K - K ^ 2 + P * lM)
    (hV : 2 * Mp * ((2 * sn * bp - 2 * sp * ap) * f2 + ap * bp * h2)
        - Lp * ((sp * ap - sn * bp) * f2 + ap * bp * g1) = P * c2) :
    2 * Mp * (K ^ 2 * bp * m) * (f2 * (K * ap ^ 2 * j ^ 2 - (K - P * dl) * (1 - (K - P * dl)) ^ 2 * si ^ 2)
        + P * (K * ap ^ 2 * j ^ 2) * h2)
      = Lp * (K * ap ^ 2 * j ^ 2) * (f1 * (K ^ 2 * bp * m - (K - P * dl) ^ 2 * (1 + (K - P * dl)) * sm)
        + P * (K ^ 2 * bp * m) * g1) := by
  subst hap hbp hf1 hL hM
  have hsi' : si = j + P * j ^ 2 * (dl + sp) :=
    ax_inv P (1 + K + P * sp) (dl + sp) j si hpp hj (by linear_combination hsi)
  have hsm' : sm = m + P * m ^ 2 * (sn - dl) :=
    ax_inv P (1 - K + P * sn) (sn - dl) m sm hpp hm (by linear_combination hsm)
  subst hsi' hsm'
  have hE1 : (K * (1 - K + P * sn) ^ 2 * j ^ 2) - ((K - P * dl) * (1 - (K - P * dl)) ^ 2 * (j + P * j ^ 2 * (dl + sp)) ^ 2) = P * (-2*K^3*dl*j^3 - 2*K^3*j^3*sp + 4*K^2*dl*j^3 + 3*K^2*dl*j^2 + 4*K^2*j^3*sp - 2*K^2*j^2*sn - 2*K*dl*j^3 - 4*K*dl*j^2 - 2*K*j^3*sp + 2*K*j^2*sn + dl*j^2) := by
    linear_combination (-K^3*dl^2*j^4 - 2*K^3*dl*j^4*sp - K^3*j^4*sp^2 + 3*K^2*P*dl^3*j^4 + 6*K^2*P*dl^2*j^4*sp + 3*K^2*P*dl*j^4*sp^2 + 2*K^2*dl^2*j^4 + 6*K^2*dl^2*j^3 + 4*K^2*dl*j^4*sp + 6*K^2*dl*j^3*sp + 2*K^2*j^4*sp^2 - 3*K*P^2*dl^4*j^4 - 6*K*P^2*dl^3*j^4*sp - 3*K*P^2*dl^2*j^4*sp^2 - 4*K*P*dl^3*j^4 - 6*K*P*dl^3*j^3 - 8*K*P*dl^2*j^4*sp - 6*K*P*dl^2*j^3*sp - 4*K*P*dl*j^4*sp^2 - K*dl^2*j^4 - 8*K*dl^2*j^3 - 3*K*dl^2*j^2 - 2*K*dl*j^4*sp - 8*K*dl*j^3*sp - K*j^4*sp^2 + K*j^2*sn^2 + P^3*dl^5*j^4 + 2*P^3*dl^4*j^4*sp + P^3*dl^3*j^4*sp^2 + 2*P^2*dl^4*j^4 + 2*P^2*dl^4*j^3 + 4*P^2*dl^3*j^4*sp + 2*P^2*dl^3*j^3*sp + 2*P^2*dl^2*j^4*sp^2 + P*dl^3*j^4 + 4*P*dl^3*j^3 + P*dl^3*j^2 + 2*P*dl^2*j^4*sp + 4*P*dl^2*j^3*sp + P*dl*j^4*sp^2 + 2*dl^2*j^3 + 2*dl^2*j^2 + 2*dl*j^3*sp) * hpp
  have hE2 : (K ^ 2 * (1 + K + P * sp) * m) - ((K - P * dl) ^ 2 * (1 + (K - P * dl)) * (m + P * m ^ 2 * (sn - dl))) = P * (K^3*dl*m^2 - K^3*m^2*sn + K^2*dl*m^2 + 3*K^2*dl*m - K^2*m^2*sn + K^2*m*sp + 2*K*dl*m) := by
    linear_combination (-3*K^2*dl^2*m^2 + 3*K^2*dl*m^2*sn + 3*K*P*dl^3*m^2 - 3*K*P*dl^2*m^2*sn - 2*K*dl^2*m^2 - 3*K*dl^2*m + 2*K*dl*m^2*sn - P^2*dl^4*m^2 + P^2*dl^3*m^2*sn + P*dl^3*m^2 + P*dl^3*m - P*dl^2*m^2*sn - dl^2*m) * hpp
  have hZ : P * (2 * (1 + K - K ^ 2 + P * lM) * (K ^ 2 * (1 + K + P * sp) * m) * (f2 * (-2*K^3*dl*j^3 - 2*K^3*j^3*sp + 4*K^2*dl*j^3 + 3*K^2*dl*j^2 + 4*K^2*j^3*sp - 2*K^2*j^2*sn - 2*K*dl*j^3 - 4*K*dl*j^2 - 2*K*j^3*sp + 2*K*j^2*sn + dl*j^2) + (K * (1 - K + P * sn) ^ 2 * j ^ 2) * h2)
      - (1 - 4 * K - K ^ 2 + P * lL) * (K * (1 - K + P * sn) ^ 2 * j ^ 2) * ((f2 + P * c1) * (K^3*dl*m^2 - K^3*m^2*sn + K^2*dl*m^2 + 3*K^2*dl*m - K^2*m^2*sn + K^2*m*sp + 2*K*dl*m) + (K ^ 2 * (1 + K + P * sp) * m) * g1)) = 0 := by
    apply ax_modp P hpp
    have hP0 : Ideal.Quotient.mk (Ideal.span {P}) P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self P)
    have hj' := congrArg (Ideal.Quotient.mk (Ideal.span {P})) hj
    have hm' := congrArg (Ideal.Quotient.mk (Ideal.span {P})) hm
    have hV' := congrArg (Ideal.Quotient.mk (Ideal.span {P})) hV
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg, map_ofNat, hP0] at hj' hm' hV' ⊢
    have hq := ax_q (Ideal.Quotient.mk (Ideal.span {P}) K) (Ideal.Quotient.mk (Ideal.span {P}) j)
      (Ideal.Quotient.mk (Ideal.span {P}) m) (Ideal.Quotient.mk (Ideal.span {P}) dl)
      (Ideal.Quotient.mk (Ideal.span {P}) sp) (Ideal.Quotient.mk (Ideal.span {P}) sn)
      (Ideal.Quotient.mk (Ideal.span {P}) f2) (Ideal.Quotient.mk (Ideal.span {P}) h2)
      (Ideal.Quotient.mk (Ideal.span {P}) g1)
      (by linear_combination hj') (by linear_combination hm') (by linear_combination hV')
    linear_combination hq
  linear_combination (2 * (1 + K - K ^ 2 + P * lM) * (K ^ 2 * (1 + K + P * sp) * m) * f2) * hE1 - ((1 - 4 * K - K ^ 2 + P * lL) * (K * (1 - K + P * sn) ^ 2 * j ^ 2) * (f2 + P * c1)) * hE2 + hZ
theorem transport {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (σ : A →+* A) (k ip im δ : A) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1)
    (hσ : σ k = k ^ p - ((p : ℕ) : A) * δ) :
    2 * (1 + k - k ^ 2) ^ p * Xi2 k im ^ p * (1 + k) ^ (2 * (p - 1)) * mfr σ p u (Xi k ip)
      = (1 - 4 * k - k ^ 2) ^ p * Xi k ip ^ p * (1 - k) ^ (p - 1) * mfr σ p u (Xi2 k im) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨c1, hc1⟩ := ax_lift p (Pl1 ℤ u p - Pl2 ℤ u p) (by
    rw [Polynomial.map_sub, Pl1_map, Pl2_map, Pl_eq p hp hp2 u hu0 hu1 hur hup hu2p, sub_self]) k
  rw [map_sub] at hc1
  have hf1 : ev k (Pl1 ℤ u p) = ev k (Pl2 ℤ u p) + ((p : ℕ) : A) * c1 := by
    linear_combination hc1
  obtain ⟨c2, hc2⟩ := ax_lift p (ax_VZ p u) (by
    rw [ax_VZ_map]; exact tlaw p hp hp5 u hu0 hu1 hur hup hu2p hup1z) k
  unfold ax_VZ at hc2
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, ev_X] at hc2
  rw [mul_pow] at hc2
  obtain ⟨lL, hlL0⟩ := ax_lift p ((1 - 4 * X - X ^ 2) ^ p - (1 - 4 * X ^ p - (X ^ p) ^ 2)) (by
    have h := av_frob_L p
    unfold elL at h
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_ofNat]
    rw [h, sub_self]) k
  simp only [map_sub, map_pow, map_mul, map_one, map_ofNat, ev_X] at hlL0
  have hlL : (1 - 4 * k - k ^ 2) ^ p = 1 - 4 * k ^ p - (k ^ p) ^ 2 + ((p : ℕ) : A) * lL := by
    linear_combination hlL0
  obtain ⟨lM, hlM0⟩ := ax_lift p ((1 + X - X ^ 2) ^ p - (1 + X ^ p - (X ^ p) ^ 2)) (by
    have h := av_frob_M p
    unfold elM at h
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_X]
    rw [h, sub_self]) k
  simp only [map_sub, map_add, map_pow, map_one, ev_X] at hlM0
  have hlM : (1 + k - k ^ 2) ^ p = 1 + k ^ p - (k ^ p) ^ 2 + ((p : ℕ) : A) * lM := by
    linear_combination hlM0
  have hΨp : ((p : ℕ) : A) * ev k (PsZ p) = (1 + k) ^ p - 1 - k ^ p := by
    have h := congrArg (ev k) (PsZ_spec p hp)
    simp only [map_mul, map_sub, map_pow, map_add, map_one, ev_C, ev_X, Int.cast_natCast] at h
    exact h
  have hΨm : ((p : ℕ) : A) * ev k ((PsZ p).comp (-X)) = (1 - k) ^ p - 1 + k ^ p := by
    have h : ev k ((C ((p : ℕ) : ℤ) * PsZ p : ℤ[X]).comp (-X))
        = ev k (((1 + X) ^ p - 1 - X ^ p : ℤ[X]).comp (-X)) := by
      rw [PsZ_spec p hp]
    simp only [mul_comp, C_comp, sub_comp, add_comp, pow_comp, one_comp, X_comp, map_mul, map_sub,
      map_pow, map_add, map_one, map_neg, ev_C, ev_X, Int.cast_natCast] at h
    rw [show (1 + -k : A) = 1 - k by ring, hodd.neg_pow] at h
    linear_combination h
  have hap : (1 - k) ^ p = 1 - k ^ p + ((p : ℕ) : A) * ev k ((PsZ p).comp (-X)) := by
    linear_combination -hΨm
  have hbp : (1 + k) ^ p = 1 + k ^ p + ((p : ℕ) : A) * ev k (PsZ p) := by
    linear_combination -hΨp
  have hF2 : ev k (Pl2 ℤ u p) = (1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip) :=
    Pl2_hom (ev k) k ip (ev_X k) h1 u p
  have hF1 : ev k (Pl1 ℤ u p) = (1 - k) ^ (p - 1) * Fe u p (Xi2 k im) :=
    Pl1_hom (ev k) k im (ev_X k) h2 u p
  have hH2 : ev k (Ql2 ℤ p u) = (1 + k) ^ (2 * (p - 1)) * Te p u (Xi k ip) := by
    have h := av_S2_hom (ev k) k ip (ev_X k) h1 (fun n => ((thz p u n : ℤ) : ℤ[X])) p
    simp only [map_intCast] at h
    rw [show Ql2 ℤ p u = av_S2 ℤ (fun n => ((thz p u n : ℤ) : ℤ[X])) p from rfl, h]
    rfl
  have hG1 : ev k (Ql1 ℤ p u) = (1 - k) ^ (p - 1) * Te p u (Xi2 k im) := by
    have h := av_S1_hom (ev k) k im (ev_X k) h2 (fun n => ((thz p u n : ℤ) : ℤ[X])) p
    simp only [map_intCast] at h
    rw [show Ql1 ℤ p u = av_S1 ℤ (fun n => ((thz p u n : ℤ) : ℤ[X])) p from rfl, h]
    rfl
  have hσξ : σ (Xi k ip) = (k ^ p - ((p : ℕ) : A) * δ) * (1 - (k ^ p - ((p : ℕ) : A) * δ)) ^ 2
      * σ ip ^ 2 := by
    rw [Xi_map, hσ]; rfl
  have hσX2 : σ (Xi2 k im) = (k ^ p - ((p : ℕ) : A) * δ) ^ 2 * (1 + (k ^ p - ((p : ℕ) : A) * δ))
      * σ im := by
    rw [Xi2_map, hσ]; rfl
  have hsi : σ ip * (1 + (k ^ p - ((p : ℕ) : A) * δ)) = 1 := by
    have h := congrArg σ h1
    simp only [map_mul, map_add, map_one, hσ] at h
    exact h
  have hsm : σ im * (1 - (k ^ p - ((p : ℕ) : A) * δ)) = 1 := by
    have h := congrArg σ h2
    simp only [map_mul, map_sub, map_one, hσ] at h
    exact h
  have hj : ip ^ p * (1 + k) ^ p = 1 := by rw [← mul_pow, h1, one_pow]
  have hm : im ^ p * (1 - k) ^ p = 1 := by rw [← mul_pow, h2, one_pow]
  have hξp : Xi k ip ^ p = k ^ p * ((1 - k) ^ p) ^ 2 * (ip ^ p) ^ 2 := by
    unfold Xi
    simp only [mul_pow, ← pow_mul, mul_comm 2 p]
  have hX2p : Xi2 k im ^ p = (k ^ p) ^ 2 * (1 + k) ^ p * im ^ p := by
    unfold Xi2
    simp only [mul_pow, ← pow_mul, mul_comm 2 p]
  have core := ax_core ((p : ℕ) : A) (k ^ p) ((1 - k) ^ p) ((1 + k) ^ p) (ip ^ p) (im ^ p) (σ ip) (σ im)
    δ (ev k (PsZ p)) (ev k ((PsZ p).comp (-X))) (ev k (Pl1 ℤ u p)) (ev k (Pl2 ℤ u p))
    (ev k (Ql2 ℤ p u)) (ev k (Ql1 ℤ p u)) c1 c2 ((1 - 4 * k - k ^ 2) ^ p) ((1 + k - k ^ 2) ^ p) lL lM
    hpp hap hbp hj hm hsi hsm hf1 hlL hlM hc2
  rw [hF2, hH2, hF1, hG1] at core
  unfold mfr
  rw [hξp, hX2p, hσξ, hσX2]
  generalize (1 + k) ^ (2 * (p - 1)) = B2 at core ⊢
  generalize (1 - k) ^ (p - 1) = A1 at core ⊢
  generalize Fe u p (Xi k ip) = F at core ⊢
  generalize Te p u (Xi k ip) = T at core ⊢
  generalize Fe u p (Xi2 k im) = F' at core ⊢
  generalize Te p u (Xi2 k im) = T' at core ⊢
  generalize (1 - 4 * k - k ^ 2) ^ p = Lp at core ⊢
  generalize (1 + k - k ^ 2) ^ p = Mp at core ⊢
  generalize (1 - k) ^ p = ap at core ⊢
  generalize (1 + k) ^ p = bp at core ⊢
  generalize k ^ p = K at core ⊢
  linear_combination core
theorem mfr_reflect {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (σ : A →+* A) (z z' δ : A) (hz : z * z' = -1) (hσ : σ z = z ^ p - ((p : ℕ) : A) * δ) :
    z ^ (3 * p - 1) * mfr σ p u z' = mfr σ p u z := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hzp : z ^ p * z' ^ p = -1 := by rw [← mul_pow, hz, hodd.neg_one_pow]
  have hsz : (z ^ p - ((p : ℕ) : A) * δ) * σ z' = -1 := by
    rw [← hσ, ← map_mul, hz, map_neg, map_one]
  have he : z' ^ p - σ z' = ((p : ℕ) : A) * δ * (z' ^ p) ^ 2 := by
    linear_combination (-σ z' + ((p : ℕ) : A) * δ * z' ^ p * σ z') * hzp
      + (z' ^ p - ((p : ℕ) : A) * δ * (z' ^ p) ^ 2) * hsz - (δ ^ 2 * (z' ^ p) ^ 2 * σ z') * hpp
  have hFr := Fe_reflect_sq (B := A) p hp hp2 hpp u hu0 hu1 hur hup1z z z' hz
  have hT : ((p : ℕ) : A) * (z ^ (p - 1) * Te p u z' + Te p u z) = 0 := by
    apply ax_modp _ hpp
    have hpQ : ((p : ℕ) : A ⧸ Ideal.span {((p : ℕ) : A)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})) p]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hzQ : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) z
        * Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) z' = -1 := by
      rw [← map_mul, hz, map_neg, map_one]
    have h := Te_reflect p hp hp2 hpQ u hu0 hu1 hur hup1z _ _ hzQ
    rw [map_add, map_mul, map_pow, ax_Te_map, ax_Te_map]
    linear_combination h
  have hz3 : z ^ (3 * p - 1) = z ^ (p - 1) * (z ^ p) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hz3]
  unfold mfr
  linear_combination (z ^ (p - 1) * (z ^ p) ^ 2 * Fe u p z') * he + Fe u p z * hσ
    + (z ^ (p - 1) * Fe u p z' * ((p : ℕ) : A) * δ * (z ^ p * z' ^ p - 1)
      + ((p : ℕ) : A) * z ^ (p - 1) * z ^ p * Te p u z') * hzp
    + (((p : ℕ) : A) * δ) * hFr - (δ * Te p u z) * hpp - z ^ p * hT
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
lemma b12t2_exists_Dz (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19) :
    ∃ Dz : ℤ[X], Pl1 ℤ u p = Pl2 ℤ u p + C ((p : ℕ) : ℤ) * Dz := by
  have hp2 : p ≠ 2 := by omega
  have h : Pl1 ℤ u p - Pl2 ℤ u p ∈ RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_sub, Pl1_map, Pl2_map,
      Pl_eq p hp hp2 u hu0 hu1 hur hup hu2p, sub_self]
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by linear_combination hq⟩
set_option maxHeartbeats 4000000 in
lemma b12t2_core {A : Type*} [CommRing A] (P K sp sn dl lL t3 f h Dk c2 : A) (hpp : P ^ 2 = 0)
    (hT : (1 - K + P * sn) * (1 + K + P * sp) * (1 - 4 * K - K ^ 2 + P * lL) * Dk
      - (-(2 * sp * (1 - K + P * sn) - sn * (1 + K + P * sp)) * (1 - 4 * K - K ^ 2 + P * lL) * f
        + K * (3 - K + P * t3) * ((2 * sn * (1 + K + P * sp) - 2 * sp * (1 - K + P * sn)) * f
          + (1 - K + P * sn) * (1 + K + P * sp) * h)) = P * c2)
    (hY : f * (K * (1 - K + P * sn) ^ 2 * (1 + K - P * dl) ^ 2
        - (K - P * dl) * (1 - K + P * dl) ^ 2 * (1 + K + P * sp) ^ 2)
      + P * K * (1 - K + P * sn) ^ 2 * (1 + K - P * dl) ^ 2 * h = 0) :
    P * ((1 - K + P * sn) * (1 + K + P * sp) * (1 - 4 * K - K ^ 2 + P * lL)
      * ((1 - K + P * sn) * (1 + K + P * sp) * Dk - (1 + K + P * sp) * (sn - dl) * f
        + 2 * (1 - K + P * sn) * (sp + dl) * f)) = 0 := by
  linear_combination ((1 - K + P * sn) * (1 + K + P * sp) * P) * hT + (3 - K + P * t3) * hY
    + (-2 * K ^ 5 * dl * h - 2 * K ^ 5 * h * sp + K ^ 4 * P * dl ^ 2 * h + 4 * K ^ 4 * P * dl * h * sn + 2 * K ^ 4 * P * dl * h * t3 + 4 * K ^ 4 * P * h * sn * sp - K ^ 4 * P * h * sp ^ 2 + 2 * K ^ 4 * P * h * sp * t3 - 2 * K ^ 4 * dl ^ 2 * f + 7 * K ^ 4 * dl * f * sn + 6 * K ^ 4 * dl * f * sp - K ^ 4 * dl * f * t3 + 8 * K ^ 4 * dl * h - K ^ 4 * f * sn ^ 2 + K ^ 4 * f * sp ^ 2 + 8 * K ^ 4 * h * sp - 2 * K ^ 3 * P ^ 2 * dl ^ 2 * h * sn - K ^ 3 * P ^ 2 * dl ^ 2 * h * t3 - 2 * K ^ 3 * P ^ 2 * dl * h * sn ^ 2 - 4 * K ^ 3 * P ^ 2 * dl * h * sn * t3 - 2 * K ^ 3 * P ^ 2 * h * sn ^ 2 * sp + 2 * K ^ 3 * P ^ 2 * h * sn * sp ^ 2 - 4 * K ^ 3 * P ^ 2 * h * sn * sp * t3 + K ^ 3 * P ^ 2 * h * sp ^ 2 * t3 + K ^ 3 * P * dl ^ 3 * f - 2 * K ^ 3 * P * dl ^ 2 * f * sn - 6 * K ^ 3 * P * dl ^ 2 * f * sp + 2 * K ^ 3 * P * dl ^ 2 * f * t3 - 5 * K ^ 3 * P * dl ^ 2 * h - 4 * K ^ 3 * P * dl * f * sn ^ 2 + 2 * K ^ 3 * P * dl * f * sn * sp - 4 * K ^ 3 * P * dl * f * sn * t3 + 4 * K ^ 3 * P * dl * f * sp ^ 2 - 6 * K ^ 3 * P * dl * f * sp * t3 - 12 * K ^ 3 * P * dl * h * sn - 2 * K ^ 3 * P * dl * h * t3 - 2 * K ^ 3 * P * f * sn ^ 2 * sp + K ^ 3 * P * f * sn ^ 2 * t3 - 2 * K ^ 3 * P * f * sn * sp ^ 2 - K ^ 3 * P * f * sp ^ 2 * t3 - 12 * K ^ 3 * P * h * sn * sp + 5 * K ^ 3 * P * h * sp ^ 2 - 2 * K ^ 3 * P * h * sp * t3 + K ^ 3 * dl * f * lL - 2 * K ^ 3 * dl * f * sn - 16 * K ^ 3 * dl * f * sp - 4 * K ^ 3 * dl * f * t3 - 4 * K ^ 3 * dl * h + K ^ 3 * f * sn ^ 2 - 5 * K ^ 3 * f * sp ^ 2 - 4 * K ^ 3 * h * sp + K ^ 2 * P ^ 3 * dl ^ 2 * h * sn ^ 2 + 2 * K ^ 2 * P ^ 3 * dl ^ 2 * h * sn * t3 + 2 * K ^ 2 * P ^ 3 * dl * h * sn ^ 2 * t3 - K ^ 2 * P ^ 3 * h * sn ^ 2 * sp ^ 2 + 2 * K ^ 2 * P ^ 3 * h * sn ^ 2 * sp * t3 - 2 * K ^ 2 * P ^ 3 * h * sn * sp ^ 2 * t3 + 2 * K ^ 2 * P ^ 2 * dl ^ 3 * f * sp - K ^ 2 * P ^ 2 * dl ^ 3 * f * t3 + K ^ 2 * P ^ 2 * dl ^ 2 * f * sn ^ 2 + 2 * K ^ 2 * P ^ 2 * dl ^ 2 * f * sn * t3 - 3 * K ^ 2 * P ^ 2 * dl ^ 2 * f * sp ^ 2 + 6 * K ^ 2 * P ^ 2 * dl ^ 2 * f * sp * t3 + 8 * K ^ 2 * P ^ 2 * dl ^ 2 * h * sn + 2 * K ^ 2 * P ^ 2 * dl ^ 2 * h * t3 - 2 * K ^ 2 * P ^ 2 * dl * f * sn ^ 2 * sp + 2 * K ^ 2 * P ^ 2 * dl * f * sn ^ 2 * t3 - K ^ 2 * P ^ 2 * dl * f * sn * sp ^ 2 - 3 * K ^ 2 * P ^ 2 * dl * f * sp ^ 2 * t3 + 4 * K ^ 2 * P ^ 2 * dl * h * sn ^ 2 + 2 * K ^ 2 * P ^ 2 * f * sn ^ 2 * sp * t3 + 2 * K ^ 2 * P ^ 2 * f * sn * sp ^ 2 * t3 + 4 * K ^ 2 * P ^ 2 * h * sn ^ 2 * sp - 8 * K ^ 2 * P ^ 2 * h * sn * sp ^ 2 - 2 * K ^ 2 * P ^ 2 * h * sp ^ 2 * t3 - K ^ 2 * P * dl ^ 3 * f + 8 * K ^ 2 * P * dl ^ 2 * f * sn + 16 * K ^ 2 * P * dl ^ 2 * f * sp + 6 * K ^ 2 * P * dl ^ 2 * f * t3 + 7 * K ^ 2 * P * dl ^ 2 * h - 3 * K ^ 2 * P * dl * f * lL * sn - 6 * K ^ 2 * P * dl * f * sn ^ 2 + 2 * K ^ 2 * P * dl * f * sn * sp - 10 * K ^ 2 * P * dl * f * sp ^ 2 + 2 * K ^ 2 * P * dl * f * sp * t3 - 4 * K ^ 2 * P * dl * h * sn - 2 * K ^ 2 * P * dl * h * t3 + 4 * K ^ 2 * P * f * sn ^ 2 * sp + 2 * K ^ 2 * P * f * sn ^ 2 * t3 + 8 * K ^ 2 * P * f * sn * sp ^ 2 + 2 * K ^ 2 * P * f * sp ^ 2 * t3 - 4 * K ^ 2 * P * h * sn * sp - 7 * K ^ 2 * P * h * sp ^ 2 - 2 * K ^ 2 * P * h * sp * t3 - K ^ 2 * c2 + 20 * K ^ 2 * dl ^ 2 * f - 3 * K ^ 2 * dl * f * lL - 20 * K ^ 2 * dl * f * sn + 12 * K ^ 2 * dl * f * sp + 2 * K ^ 2 * dl * f * t3 - 8 * K ^ 2 * dl * h + 5 * K ^ 2 * f * sn ^ 2 + 7 * K ^ 2 * f * sp ^ 2 - 8 * K ^ 2 * h * sp - K * P ^ 4 * dl ^ 2 * h * sn ^ 2 * t3 + K * P ^ 4 * h * sn ^ 2 * sp ^ 2 * t3 + K * P ^ 3 * dl ^ 3 * f * sp ^ 2 - 2 * K * P ^ 3 * dl ^ 3 * f * sp * t3 - K * P ^ 3 * dl ^ 2 * f * sn ^ 2 * t3 + 3 * K * P ^ 3 * dl ^ 2 * f * sp ^ 2 * t3 - 3 * K * P ^ 3 * dl ^ 2 * h * sn ^ 2 - 2 * K * P ^ 3 * dl ^ 2 * h * sn * t3 + 2 * K * P ^ 3 * dl * h * sn ^ 2 * t3 + 3 * K * P ^ 3 * h * sn ^ 2 * sp ^ 2 + 2 * K * P ^ 3 * h * sn ^ 2 * sp * t3 + 2 * K * P ^ 3 * h * sn * sp ^ 2 * t3 - 4 * K * P ^ 2 * dl ^ 3 * f * sp - 2 * K * P ^ 2 * dl ^ 3 * f * t3 - 3 * K * P ^ 2 * dl ^ 2 * f * sn ^ 2 - 2 * K * P ^ 2 * dl ^ 2 * f * sn * t3 + 11 * K * P ^ 2 * dl ^ 2 * f * sp ^ 2 + 2 * K * P ^ 2 * dl ^ 2 * f * sp * t3 - 6 * K * P ^ 2 * dl ^ 2 * h * sn - K * P ^ 2 * dl ^ 2 * h * t3 + 2 * K * P ^ 2 * dl * f * lL * sn ^ 2 - 2 * K * P ^ 2 * dl * f * lL * sn * sp - K * P ^ 2 * dl * f * lL * sp ^ 2 - 8 * K * P ^ 2 * dl * f * sn ^ 2 * sp + 2 * K * P ^ 2 * dl * f * sn ^ 2 * t3 - 4 * K * P ^ 2 * dl * f * sn * sp ^ 2 + 4 * K * P ^ 2 * dl * f * sp ^ 2 * t3 + 6 * K * P ^ 2 * dl * h * sn ^ 2 + 4 * K * P ^ 2 * dl * h * sn * t3 + 2 * K * P ^ 2 * f * sn ^ 2 * sp * t3 - 2 * K * P ^ 2 * f * sn * sp ^ 2 * t3 + 6 * K * P ^ 2 * h * sn ^ 2 * sp + 6 * K * P ^ 2 * h * sn * sp ^ 2 + 4 * K * P ^ 2 * h * sn * sp * t3 + K * P ^ 2 * h * sp ^ 2 * t3 + K * P * c2 * sn - K * P * c2 * sp - 5 * K * P * dl ^ 3 * f - 6 * K * P * dl ^ 2 * f * sn + 10 * K * P * dl ^ 2 * f * sp - 2 * K * P * dl ^ 2 * f * t3 - 3 * K * P * dl ^ 2 * h + 2 * K * P * dl * f * lL * sn - 4 * K * P * dl * f * lL * sp - 26 * K * P * dl * f * sn * sp + 4 * K * P * dl * f * sn * t3 + 8 * K * P * dl * f * sp ^ 2 + 6 * K * P * dl * f * sp * t3 + 12 * K * P * dl * h * sn + 2 * K * P * dl * h * t3 + 6 * K * P * f * sn ^ 2 * sp + K * P * f * sn ^ 2 * t3 - 6 * K * P * f * sn * sp ^ 2 - K * P * f * sp ^ 2 * t3 + 12 * K * P * h * sn * sp + 3 * K * P * h * sp ^ 2 + 2 * K * P * h * sp * t3 - 4 * K * dl ^ 2 * f - K * dl * f * lL - 6 * K * dl * f * sn + 4 * K * dl * f * t3 + 6 * K * dl * h + 3 * K * f * sn ^ 2 - 3 * K * f * sp ^ 2 + 6 * K * h * sp - P ^ 4 * dl ^ 3 * f * sp ^ 2 * t3 - 3 * P ^ 3 * dl ^ 3 * f * sp ^ 2 - 2 * P ^ 3 * dl ^ 3 * f * sp * t3 - 2 * P ^ 3 * dl ^ 2 * f * sp ^ 2 * t3 + 2 * P ^ 3 * dl * f * lL * sn ^ 2 * sp + P ^ 3 * dl * f * lL * sn * sp ^ 2 + P ^ 2 * c2 * sn * sp - 6 * P ^ 2 * dl ^ 3 * f * sp - P ^ 2 * dl ^ 3 * f * t3 - 6 * P ^ 2 * dl ^ 2 * f * sp ^ 2 - 4 * P ^ 2 * dl ^ 2 * f * sp * t3 + 2 * P ^ 2 * dl * f * lL * sn ^ 2 + 6 * P ^ 2 * dl * f * lL * sn * sp + P ^ 2 * dl * f * lL * sp ^ 2 + 2 * P ^ 2 * dl * f * sn ^ 2 * sp + P ^ 2 * dl * f * sn * sp ^ 2 - P ^ 2 * dl * f * sp ^ 2 * t3 + P * c2 * sn + P * c2 * sp - 3 * P * dl ^ 3 * f - 12 * P * dl ^ 2 * f * sp - 2 * P * dl ^ 2 * f * t3 + 5 * P * dl * f * lL * sn + 4 * P * dl * f * lL * sp + 2 * P * dl * f * sn ^ 2 + 6 * P * dl * f * sn * sp - 2 * P * dl * f * sp ^ 2 - 2 * P * dl * f * sp * t3 + c2 - 6 * dl ^ 2 * f + 3 * dl * f * lL + 5 * dl * f * sn - 2 * dl * f * sp - dl * f * t3) * hpp
set_option maxHeartbeats 4000000 in
theorem b12t2_fix_mu {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (σ : A →+* A) (k ip im iL δ : A) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1)
    (hiL : iL * (1 - 4 * k - k ^ 2) = 1)
    (hσ : σ k = k ^ p - ((p : ℕ) : A) * δ) (hmx : mfr σ p u (Xi k ip) = 0) :
    Fe u p (Xi2 k im) * Mu k im = σ (Mu k im) * Fe u p (Xi k ip) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp1 : 1 ≤ p := hp.one_le
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨Dz, hD⟩ := b12t2_exists_Dz p hp hp5 u hu0 hu1 hur hup hu2p
  have hlaw := b12t2_law p hp hp5 u hu0 hu1 hur hup hu2p hup1z Dz hD
  obtain ⟨c2, hc2⟩ := ax_lift p (((1 - X ^ 2) * (1 - 4 * X - X ^ 2)) ^ p * Dz
    - (-(2 * PsZ p * (1 - X) ^ p - (PsZ p).comp (-X) * (1 + X) ^ p) * (1 - 4 * X - X ^ 2) ^ p * Pl2 ℤ u p
      + (X * (3 - X)) ^ p * ((2 * (PsZ p).comp (-X) * (1 + X) ^ p - 2 * PsZ p * (1 - X) ^ p) * Pl2 ℤ u p
        + (1 - X ^ 2) ^ p * Ql2 ℤ p u))) (by
      unfold b12t2_T Psm Psp elL at hlaw
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_neg, Polynomial.map_comp,
        Polynomial.map_ofNat, Pl2_map, ax_Ql2_map]
      exact hlaw) k
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_neg, ev_X] at hc2
  obtain ⟨lL, hlL0⟩ := ax_lift p ((1 - 4 * X - X ^ 2) ^ p - (1 - 4 * X ^ p - (X ^ p) ^ 2)) (by
    have h := av_frob_L p
    unfold elL at h
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_ofNat]
    rw [h, sub_self]) k
  simp only [map_sub, map_pow, map_mul, map_one, map_ofNat, ev_X] at hlL0
  have hlL : (1 - 4 * k - k ^ 2) ^ p = 1 - 4 * k ^ p - (k ^ p) ^ 2 + ((p : ℕ) : A) * lL := by
    linear_combination hlL0
  obtain ⟨t3, ht30⟩ := ax_lift p ((3 - X) ^ p - (3 - X ^ p)) (by
    have h : (3 - X : (ZMod p)[X]) ^ p = 3 - X ^ p := by
      rw [← ZMod.expand_card (3 - X : (ZMod p)[X])]; simp only [map_sub, map_ofNat, expand_X]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    rw [h, sub_self]) k
  simp only [map_sub, map_pow, map_ofNat, ev_X] at ht30
  have h3p : (3 - k) ^ p = 3 - k ^ p + ((p : ℕ) : A) * t3 := by linear_combination ht30
  have hΨp : ((p : ℕ) : A) * ev k (PsZ p) = (1 + k) ^ p - 1 - k ^ p := by
    have h := congrArg (ev k) (PsZ_spec p hp)
    simp only [map_mul, map_sub, map_pow, map_add, map_one, ev_C, ev_X, Int.cast_natCast] at h
    exact h
  have hΨm : ((p : ℕ) : A) * ev k ((PsZ p).comp (-X)) = (1 - k) ^ p - 1 + k ^ p := by
    have h : ev k ((C ((p : ℕ) : ℤ) * PsZ p : ℤ[X]).comp (-X))
        = ev k (((1 + X) ^ p - 1 - X ^ p : ℤ[X]).comp (-X)) := by
      rw [PsZ_spec p hp]
    simp only [mul_comp, C_comp, sub_comp, add_comp, pow_comp, one_comp, X_comp, map_mul, map_sub,
      map_pow, map_add, map_one, map_neg, ev_C, ev_X, Int.cast_natCast] at h
    rw [show (1 + -k : A) = 1 - k by ring, hodd.neg_pow] at h
    linear_combination h
  have hap : (1 - k) ^ p = 1 - k ^ p + ((p : ℕ) : A) * ev k ((PsZ p).comp (-X)) := by
    linear_combination -hΨm
  have hbp : (1 + k) ^ p = 1 + k ^ p + ((p : ℕ) : A) * ev k (PsZ p) := by
    linear_combination -hΨp
  have hF2 : ev k (Pl2 ℤ u p) = (1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip) :=
    Pl2_hom (ev k) k ip (ev_X k) h1 u p
  have hF1 : ev k (Pl1 ℤ u p) = (1 - k) ^ (p - 1) * Fe u p (Xi2 k im) :=
    Pl1_hom (ev k) k im (ev_X k) h2 u p
  have hH2 : ev k (Ql2 ℤ p u) = (1 + k) ^ (2 * (p - 1)) * Te p u (Xi k ip) := by
    have h := av_S2_hom (ev k) k ip (ev_X k) h1 (fun n => ((thz p u n : ℤ) : ℤ[X])) p
    simp only [map_intCast] at h
    rw [show Ql2 ℤ p u = av_S2 ℤ (fun n => ((thz p u n : ℤ) : ℤ[X])) p from rfl, h]
    rfl
  have hDe : ev k (Pl1 ℤ u p) = ev k (Pl2 ℤ u p) + ((p : ℕ) : A) * ev k Dz := by
    have h := congrArg (ev k) hD
    simp only [map_add, map_mul, ev_C, Int.cast_natCast] at h
    exact h
  have hT : (1 - k) ^ p * (1 + k) ^ p * (1 - 4 * k - k ^ 2) ^ p * ev k Dz
      - (-(2 * ev k (PsZ p) * (1 - k) ^ p - ev k ((PsZ p).comp (-X)) * (1 + k) ^ p)
          * (1 - 4 * k - k ^ 2) ^ p * ev k (Pl2 ℤ u p)
        + k ^ p * (3 - k) ^ p * ((2 * ev k ((PsZ p).comp (-X)) * (1 + k) ^ p
          - 2 * ev k (PsZ p) * (1 - k) ^ p) * ev k (Pl2 ℤ u p)
          + (1 - k) ^ p * (1 + k) ^ p * ev k (Ql2 ℤ p u))) = ((p : ℕ) : A) * c2 := by
    have e1 : ((1 - k ^ 2) * (1 - 4 * k - k ^ 2)) ^ p
        = (1 - k) ^ p * (1 + k) ^ p * (1 - 4 * k - k ^ 2) ^ p := by
      rw [show (1 - k ^ 2) = (1 - k) * (1 + k) by ring, mul_pow, mul_pow]
    have e2 : (k * (3 - k)) ^ p = k ^ p * (3 - k) ^ p := mul_pow _ _ _
    have e3 : (1 - k ^ 2) ^ p = (1 - k) ^ p * (1 + k) ^ p := by
      rw [show (1 - k ^ 2) = (1 - k) * (1 + k) by ring, mul_pow]
    rw [e1, e2, e3] at hc2
    linear_combination hc2
  rw [hap, hbp, hlL, h3p] at hT
  unfold mfr at hmx
  have hσξ : σ (Xi k ip) = (k ^ p - ((p : ℕ) : A) * δ) * (1 - (k ^ p - ((p : ℕ) : A) * δ)) ^ 2
      * σ ip ^ 2 := by
    rw [Xi_map, hσ]; rfl
  have hξp : Xi k ip ^ p = k ^ p * ((1 - k) ^ p) ^ 2 * (ip ^ p) ^ 2 := by
    unfold Xi
    simp only [mul_pow, ← pow_mul, mul_comm 2 p]
  rw [hσξ, hξp, hap] at hmx
  have hsi : σ ip * (1 + (k ^ p - ((p : ℕ) : A) * δ)) = 1 := by
    have h := congrArg σ h1
    simp only [map_mul, map_add, map_one, hσ] at h
    exact h
  have hsm : σ im * (1 - (k ^ p - ((p : ℕ) : A) * δ)) = 1 := by
    have h := congrArg σ h2
    simp only [map_mul, map_sub, map_one, hσ] at h
    exact h
  have hj : ip ^ p * (1 + k ^ p + ((p : ℕ) : A) * ev k (PsZ p)) = 1 := by
    rw [← hbp, ← mul_pow, h1, one_pow]
  have hm : im ^ p * (1 - k ^ p + ((p : ℕ) : A) * ev k ((PsZ p).comp (-X))) = 1 := by
    rw [← hap, ← mul_pow, h2, one_pow]
  have hiLp : iL ^ p * (1 - 4 * k ^ p - (k ^ p) ^ 2 + ((p : ℕ) : A) * lL) = 1 := by
    rw [← hlL, ← mul_pow, hiL, one_pow]
  have hbq : (1 + k) ^ (2 * (p - 1)) * (1 + k) ^ 2
      = (1 + k ^ p + ((p : ℕ) : A) * ev k (PsZ p)) ^ 2 := by
    rw [← hbp, ← pow_add, ← pow_mul, show 2 * (p - 1) + 2 = p * 2 by omega]
  have haq : (1 - k) ^ (p - 1) * (1 - k) = 1 - k ^ p + ((p : ℕ) : A) * ev k ((PsZ p).comp (-X)) := by
    rw [← hap, ← pow_succ, Nat.sub_add_cancel hp1]
  generalize ((p : ℕ) : A) = P at *
  generalize k ^ p = K at *
  generalize ev k (PsZ p) = sp at *
  generalize ev k ((PsZ p).comp (-X)) = sn at *
  generalize ev k (Pl2 ℤ u p) = F2v at *
  generalize ev k (Ql2 ℤ p u) = H2v at *
  generalize ev k (Pl1 ℤ u p) = F1v at *
  generalize ev k Dz = Dk at *
  generalize Fe u p (Xi k ip) = Fx at *
  generalize Te p u (Xi k ip) = Tx at *
  generalize Fe u p (Xi2 k im) = Fy at *
  generalize (1 + k) ^ (2 * (p - 1)) = bq at *
  generalize (1 - k) ^ (p - 1) = aq at *
  generalize ip ^ p = j at *
  generalize im ^ p = m at *
  generalize iL ^ p = iLp at *
  generalize σ ip = si at *
  have hmfr := hmx
  have hY : F2v * (K * (1 - K + P * sn) ^ 2 * (1 + K - P * δ) ^ 2
        - (K - P * δ) * (1 - K + P * δ) ^ 2 * (1 + K + P * sp) ^ 2)
      + P * K * (1 - K + P * sn) ^ 2 * (1 + K - P * δ) ^ 2 * H2v = 0 := by
    linear_combination (bq * (K - P * δ + 1) ^ 2 * (K + P * sp + 1) ^ 2)  *  hmfr + (-Fx * K * bq * (j * (K + P * sp + 1) + 1) * (-K + P * sn + 1) ^ 2 * (K - P * δ + 1) ^ 2 - K * P * Tx * bq * (j * (K + P * sp + 1) + 1) * (-K + P * sn + 1) ^ 2 * (K - P * δ + 1) ^ 2)  *  hj + (Fx * bq * (K - P * δ) * (si * (K - P * δ + 1) + 1) * (-K + P * δ + 1) ^ 2 * (K + P * sp + 1) ^ 2)  *  hsi + (K * (-K + P * sn + 1) ^ 2 * (K - P * δ + 1) ^ 2 - (K - P * δ) * (-K + P * δ + 1) ^ 2 * (K + P * sp + 1) ^ 2)  *  hF2 + (K * P * (-K + P * sn + 1) ^ 2 * (K - P * δ + 1) ^ 2)  *  hH2
  have hcore := b12t2_core P K sp sn δ lL t3 F2v H2v Dk c2 hpp (by linear_combination hT) hY
  have hZ : P * ((1 - K + P * sn) * (1 + K + P * sp) * Dk - (1 + K + P * sp) * (sn - δ) * F2v
      + 2 * (1 - K + P * sn) * (sp + δ) * F2v) = 0 := by
    linear_combination (m * j * iLp) * hcore
      - (P * ((1 - K + P * sn) * (1 + K + P * sp) * Dk - (1 + K + P * sp) * (sn - δ) * F2v
        + 2 * (1 - K + P * sn) * (sp + δ) * F2v) * j * (1 + K + P * sp) * iLp
        * (1 - 4 * K - K ^ 2 + P * lL)) * hm
      - (P * ((1 - K + P * sn) * (1 + K + P * sp) * Dk - (1 + K + P * sp) * (sn - δ) * F2v
        + 2 * (1 - K + P * sn) * (sp + δ) * F2v) * iLp * (1 - 4 * K - K ^ 2 + P * lL)) * hj
      - (P * ((1 - K + P * sn) * (1 + K + P * sp) * Dk - (1 + K + P * sp) * (sn - δ) * F2v
        + 2 * (1 - K + P * sn) * (sp + δ) * F2v)) * hiLp
  have hFy : Fy = m * (1 - k) * (F2v + P * Dk) := by
    have hF1' : F2v + P * Dk = aq * Fy := by rw [← hDe, hF1]
    linear_combination (-Fy) * hm + (-Fy * m) * haq + (-(m * (1 - k))) * hF1'
  have hFx : Fx = j ^ 2 * (1 + k) ^ 2 * F2v := by
    linear_combination (-(Fx * (j * (1 + K + P * sp) + 1))) * hj + (-(j ^ 2 * Fx)) * hbq
      + (-(j ^ 2 * (1 + k) ^ 2)) * hF2
  have hsm' : σ im = m + P * m ^ 2 * (sn - δ) :=
    ax_inv P (1 - K + P * sn) (sn - δ) m (σ im) hpp hm (by linear_combination hsm)
  rw [Mu_map, hσ]
  unfold Mu
  rw [hFy, hFx, hsm']
  linear_combination ((1 + k) ^ 2 * m * (F2v + P * Dk)) * h2 + ((1 + k) ^ 2 * m ^ 2 * j) * hZ
    - ((1 + k) ^ 2 * P * (m * Dk * j * (1 + K + P * sp))) * hm
    - ((1 + k) ^ 2 * P * (m * Dk - m ^ 2 * (sn - δ) * F2v)) * hj
    - ((1 + k) ^ 2 * P * 2 * j * m * (sp + δ) * F2v) * hm
    + ((1 + k) ^ 2 * (-(2 + (j * (1 + K + P * sp) - 1) - 2 * P * (sp + δ) * j)
      * (m + P * m ^ 2 * (sn - δ)) * F2v)) * hj
    + ((1 + k) ^ 2 * (2 * (sp + δ) * j * m ^ 2 * (sn - δ) * F2v
      - (sp + δ) ^ 2 * j ^ 2 * (m + P * m ^ 2 * (sn - δ)) * F2v)) * hpp
end OMA.H4
end
section
namespace OMA.H4
section CM
variable {B : Type*} [CommRing B]
def P8 (k : B) : B := k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1
def e_ip (k t : B) : B := t ^ 4 * (9375 - 8750 * k + 4375 * k ^ 2 - 8750 * k ^ 3 + 8750 * k ^ 4 - 4375 * k ^ 5 - 625 * k ^ 7)
def e_im (k t : B) : B := t ^ 4 * (9375 + 10000 * k + 5625 * k ^ 2 + 1250 * k ^ 3 + 1250 * k ^ 4 + 5625 * k ^ 5 + 1250 * k ^ 6 + 625 * k ^ 7)
def e_kp (k t : B) : B := t ^ 1 * (9 - 17 * k - 24 * k ^ 2 - 10 * k ^ 3 + 20 * k ^ 4 - 13 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)
def e_ipp (k t : B) : B := t ^ 4 * (4625 + 4000 * k + 4875 * k ^ 2 + 3750 * k ^ 3 - 6250 * k ^ 4 + 6375 * k ^ 5 + 750 * k ^ 6 + 875 * k ^ 7)
def e_imp (k t : B) : B := t ^ 4 * (2625 - 37750 * k - 22375 * k ^ 2 + 8750 * k ^ 3 + 16250 * k ^ 4 - 24625 * k ^ 5 - 4500 * k ^ 6 - 3375 * k ^ 7)
def e_px (k t : B) : B := t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)
def e_gam (k t : B) : B := t ^ 1 * (6 - 46 * k - 52 * k ^ 2 + 30 * k ^ 3 + 30 * k ^ 4 - 42 * k ^ 5 - 8 * k ^ 6 - 6 * k ^ 7)
def e_py (k t : B) : B := t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7)
def e_ka (k t : B) : B := t ^ 1 * (95 + 17 * k - 76 * k ^ 2 - 50 * k ^ 3 + 120 * k ^ 4 - 45 * k ^ 5 + 1 * k ^ 6 - 8 * k ^ 7)
def e_ikp (k t : B) : B := t ^ 4 * (2625 - 2750 * k + 12625 * k ^ 2 + 8750 * k ^ 3 - 18750 * k ^ 4 + 10375 * k ^ 5 + 500 * k ^ 6 + 1625 * k ^ 7)
def e_ikm (k t : B) : B := t ^ 4 * (-375 - 1000 * k + 4875 * k ^ 2 + 3750 * k ^ 3 - 6250 * k ^ 4 + 6375 * k ^ 5 + 750 * k ^ 6 + 875 * k ^ 7)
def e_yi (k t : B) : B := t ^ 3 * (1125 - 1750 * k + 8125 * k ^ 2 + 5750 * k ^ 3 - 11750 * k ^ 4 + 6875 * k ^ 5 + 500 * k ^ 6 + 1125 * k ^ 7)
def e_ei (k t : B) : B := t ^ 2 * (3 - 10 * k + 45 * k ^ 2 + 30 * k ^ 3 - 70 * k ^ 4 + 29 * k ^ 5 + 5 * k ^ 7)
set_option maxHeartbeats 0 in
lemma cm_r1 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ip k t*(k + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-625*t^4) * hk + (1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r2 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_im k t*(1 - k) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-625*t^4) * hk + (1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r3 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ipp k t*(e_kp k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-1750*k^6*t^5 - 625*k^5*t^5 - 12000*k^4*t^5 + 18000*k^3*t^5 - 16250*k^2*t^5 - 14750*k*t^5 - 12125*t^5) * hk + (t^4*(-875*k^7 - 750*k^6 - 6375*k^5 + 6250*k^4 - 3750*k^3 - 4875*k^2 - 4000*k + 5375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r4 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_imp k t*(1 - e_kp k t) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-6750*k^6*t^5 - 5625*k^5*t^5 - 44750*k^4*t^5 + 53750*k^3*t^5 - 10000*k^2*t^5 - 90500*k*t^5 - 97375*t^5) * hk + (t^4*(3375*k^7 + 4500*k^6 + 24625*k^5 - 16250*k^4 - 8750*k^3 + 22375*k^2 + 37750*k + 7375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r5 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_px k t = e_ip k t^2*k*(1 - k)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-390625*k^9*t^8 + 1171875*k^8*t^8 - 4296875*k^7*t^8 + 15234375*k^6*t^8 - 34375000*k^5*t^8 + 53515625*k^4*t^8 - 69921875*k^3*t^8 + 89453125*k^2*t^8 - 100390625*k*t^8 + 87500000*t^8) * hk + (t^7*(-6250000*k^7 - 2500000*k^6 - 41250000*k^5 + 67500000*k^4 - 32500000*k^3 - 46250000*k^2 + 10000000*k - 8750000) + t^6*(-625000*k^7 - 250000*k^6 - 4125000*k^5 + 6750000*k^4 - 3250000*k^3 - 4625000*k^2 + 1000000*k - 875000) + t^5*(-62500*k^7 - 25000*k^6 - 412500*k^5 + 675000*k^4 - 325000*k^3 - 462500*k^2 + 100000*k - 87500) + t^4*(-6250*k^7 - 2500*k^6 - 41250*k^5 + 67500*k^4 - 32500*k^3 - 46250*k^2 + 10000*k - 8750) + t^3*(-625*k^7 - 250*k^6 - 4125*k^5 + 6750*k^4 - 3250*k^3 - 4625*k^2 + 1000*k - 875)) * ht
set_option maxHeartbeats 0 in
lemma cm_r6 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ipp k t^2*e_kp k t*(1 - e_kp k t)^2 = e_im k t*k^2*(k + 1) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-6125000*k^27*t^11 - 13562500*k^26*t^11 - 177093750*k^25*t^11 - 49546875*k^24*t^11 - 1595687500*k^23*t^11 + 2521031250*k^22*t^11 - 9705656250*k^21*t^11 + 20720671875*k^20*t^11 - 6125000*k^20*t^10 - 59874218750*k^19*t^11 - 10500000*k^19*t^10 + 80234343750*k^18*t^11 - 132031250*k^18*t^10 - 162818906250*k^17*t^11 + 23468750*k^17*t^10 + 212615437500*k^16*t^11 - 823593750*k^16*t^10 - 189959593750*k^15*t^11 + 1585968750*k^15*t^10 - 125060250000*k^14*t^11 - 4072375000*k^14*t^10 - 3104468750*k^13*t^11 + 5740843750*k^13*t^10 - 1531250*k^13*t^9 + 177215093750*k^12*t^11 - 15503156250*k^12*t^10 - 1859375*k^12*t^9 - 229660687500*k^11*t^11 + 11106343750*k^11*t^10 - 22125000*k^11*t^9 - 312460562500*k^10*t^11 - 1756718750*k^10*t^10 + 13703125*k^10*t^9 - 110861656250*k^9*t^11 - 10751625000*k^9*t^10 - 79875000*k^9*t^9 + 3990031250*k^8*t^11 - 11723968750*k^8*t^10 + 153781250*k^8*t^9 + 7541656250*k^7*t^11 - 3496593750*k^7*t^10 - 292812500*k^7*t^9 - 223764625000*k^6*t^11 + 451468750*k^6*t^10 - 10812500*k^6*t^9 - 275637187500*k^5*t^11 - 6851843750*k^5*t^10 - 14656250*k^5*t^9 - 149068078125*k^4*t^11 - 11585250000*k^4*t^10 - 100375000*k^4*t^9 + 25674781250*k^3*t^11 - 15962093750*k^3*t^10 - 42562500*k^3*t^9 + 58272000000*k^2*t^11 - 5121718750*k^2*t^10 - 259515625*k^2*t^9 - 625*k^2*t^4 + 31077093750*k*t^11 + 256781250*k*t^10 - 144375000*k*t^9 - 1250*k*t^4 + 4968765625*t^11 + 1659718750*t^10 - 88734375*t^9 - 1250*t^4) * hk + (t^10*(-312500000*k^7 + 625000000*k^6 - 562500000*k^5 + 9375000000*k^4 - 3125000000*k^3 - 12812500000*k^2 - 8750000000*k + 1062500000) + t^9*(131250000*k^7 + 237500000*k^6 + 1156250000*k^5 + 62500000*k^4 + 312500000*k^3 - 18750000*k^2 - 25000000*k - 406250000) + t^8*(12500000*k^7 + 25000000*k^6 + 112500000*k^5 + 25000000*k^4 + 25000000*k^3 + 12500000*k^2 - 12500000) + t^7*(1250000*k^7 + 2500000*k^6 + 11250000*k^5 + 2500000*k^4 + 2500000*k^3 + 1250000*k^2 - 1250000) + t^6*(125000*k^7 + 250000*k^6 + 1125000*k^5 + 250000*k^4 + 250000*k^3 + 125000*k^2 - 125000) + t^5*(12500*k^7 + 25000*k^6 + 112500*k^5 + 25000*k^4 + 25000*k^3 + 12500*k^2 - 12500) + t^4*(1250*k^7 + 2500*k^6 + 11250*k^5 + 2500*k^4 + 2500*k^3 + 1250*k^2 - 1250)) * ht
set_option maxHeartbeats 0 in
lemma cm_r7 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_imp k t*e_kp k t^2*e_px k t*(e_kp k t + 1) = -1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (16875000*k^27*t^10 + 37687500*k^26*t^10 + 473281250*k^25*t^10 + 97765625*k^24*t^10 + 3931031250*k^23*t^10 - 7302812500*k^22*t^10 + 22760000000*k^21*t^10 - 52452921875*k^20*t^10 - 8437500*k^20*t^9 + 145510343750*k^19*t^10 - 14625000*k^19*t^9 - 182001281250*k^18*t^10 - 174484375*k^18*t^9 + 329513281250*k^17*t^10 + 49046875*k^17*t^9 - 476755187500*k^16*t^10 - 959953125*k^16*t^9 + 285461531250*k^15*t^10 + 2242109375*k^15*t^9 + 601237437500*k^14*t^10 - 4651250000*k^14*t^9 + 30858968750*k^13*t^10 + 6313765625*k^13*t^9 - 1538686656250*k^12*t^10 - 17629328125*k^12*t^9 + 1039118875000*k^11*t^10 + 11370140625*k^11*t^9 + 1767302625000*k^10*t^10 + 12017828125*k^10*t^9 - 663820718750*k^9*t^10 - 16962062500*k^9*t^9 - 1594695593750*k^8*t^10 - 36657640625*k^8*t^9 + 816939468750*k^7*t^10 + 28245390625*k^7*t^9 + 1298686500000*k^6*t^10 + 20832265625*k^6*t^9 - 118420437500*k^5*t^10 - 26626046875*k^5*t^9 - 433023078125*k^4*t^10 - 23355187500*k^4*t^9 + 270875000*k^3*t^10 + 6340734375*k^3*t^9 + 87267593750*k^2*t^10 + 6442890625*k^2*t^9 - 32432375000*k*t^10 - 2542453125*k*t^9 + 7049421875*t^10 + 648546875*t^9) * hk + (t^9*(87500000*k^7 + 75000000*k^6 + 637500000*k^5 - 625000000*k^4 + 375000000*k^3 + 487500000*k^2 + 400000000*k - 537500000) - 100000000*t^8 - 10000000*t^7 - 1000000*t^6 - 100000*t^5 - 10000*t^4 - 1000*t^3 - 100*t^2 - 10*t - 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r8 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_gam k t = e_im k t*e_imp k t*e_px k t*(e_kp k t + 1)^2*(k + 1)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (5273437500*k^29*t^13 + 30234375000*k^28*t^13 + 219443359375*k^27*t^13 + 649541015625*k^26*t^13 + 2284287109375*k^25*t^13 + 3184775390625*k^24*t^13 + 6989697265625*k^23*t^13 + 3063271484375*k^22*t^13 - 5273437500*k^22*t^12 + 18323447265625*k^21*t^13 - 27597656250*k^21*t^12 + 39158974609375*k^20*t^13 - 171367187500*k^20*t^12 + 79127382812500*k^19*t^13 - 437207031250*k^19*t^12 + 91261757812500*k^18*t^13 - 1201406250000*k^18*t^12 - 36777714843750*k^17*t^13 - 1254628906250*k^17*t^12 + 81116464843750*k^16*t^13 - 1692480468750*k^16*t^12 + 539468613281250*k^15*t^13 - 1622714843750*k^15*t^12 + 1318359375*k^15*t^11 + 491091230468750*k^14*t^13 - 6471308593750*k^14*t^12 + 6240234375*k^14*t^11 - 207514042968750*k^13*t^13 - 18665351562500*k^13*t^12 + 31152343750*k^13*t^11 - 120770058593750*k^12*t^13 - 12195878906250*k^12*t^12 + 66347656250*k^12*t^11 + 1056845839843750*k^11*t^13 + 5129238281250*k^11*t^12 + 120498046875*k^11*t^11 + 1327939199218750*k^10*t^13 - 12597832031250*k^10*t^12 + 86650390625*k^10*t^11 + 86576328125000*k^9*t^13 - 52957011718750*k^9*t^12 + 18183593750*k^9*t^11 - 506832304687500*k^8*t^13 - 47144296875000*k^8*t^12 + 285664062500*k^8*t^11 + 503323583984375*k^7*t^13 + 962128906250*k^7*t^12 + 587929687500*k^7*t^11 + 1200235087890625*k^6*t^13 + 5009980468750*k^6*t^12 + 394394531250*k^6*t^11 + 573156396484375*k^5*t^13 - 41952675781250*k^5*t^12 + 30478515625*k^5*t^11 - 136654833984375*k^4*t^13 - 57444316406250*k^4*t^12 + 177373046875*k^4*t^11 - 168838623046875*k^3*t^13 - 22059570312500*k^3*t^12 + 674355468750*k^3*t^11 - 7466650390625*k^2*t^13 + 4139277343750*k^2*t^12 + 680488281250*k^2*t^11 + 8822587890625*k*t^13 + 3022890625000*k*t^12 + 239208984375*k*t^11 - 2494189453125*t^13 + 62402343750*t^12 + 966796875*t^11) * hk + (t^12*(225000000000*k^7 + 350000000000*k^6 + 1725000000000*k^5 - 750000000000*k^4 - 750000000000*k^3 + 825000000000*k^2 + 1700000000000*k + 75000000000) + t^11*(47500000000*k^7 + 65000000000*k^6 + 337500000000*k^5 - 225000000000*k^4 - 225000000000*k^3 + 307500000000*k^2 + 430000000000*k - 37500000000) + t^10*(6000000000*k^7 + 8000000000*k^6 + 42000000000*k^5 - 30000000000*k^4 - 30000000000*k^3 + 52000000000*k^2 + 46000000000*k - 6000000000) + t^9*(600000000*k^7 + 800000000*k^6 + 4200000000*k^5 - 3000000000*k^4 - 3000000000*k^3 + 5200000000*k^2 + 4600000000*k - 600000000) + t^8*(60000000*k^7 + 80000000*k^6 + 420000000*k^5 - 300000000*k^4 - 300000000*k^3 + 520000000*k^2 + 460000000*k - 60000000) + t^7*(6000000*k^7 + 8000000*k^6 + 42000000*k^5 - 30000000*k^4 - 30000000*k^3 + 52000000*k^2 + 46000000*k - 6000000) + t^6*(600000*k^7 + 800000*k^6 + 4200000*k^5 - 3000000*k^4 - 3000000*k^3 + 5200000*k^2 + 4600000*k - 600000) + t^5*(60000*k^7 + 80000*k^6 + 420000*k^5 - 300000*k^4 - 300000*k^3 + 520000*k^2 + 460000*k - 60000) + t^4*(6000*k^7 + 8000*k^6 + 42000*k^5 - 30000*k^4 - 30000*k^3 + 52000*k^2 + 46000*k - 6000) + t^3*(600*k^7 + 800*k^6 + 4200*k^5 - 3000*k^4 - 3000*k^3 + 5200*k^2 + 4600*k - 600) + t^2*(60*k^7 + 80*k^6 + 420*k^5 - 300*k^4 - 300*k^3 + 520*k^2 + 460*k - 60) + t*(6*k^7 + 8*k^6 + 42*k^5 - 30*k^4 - 30*k^3 + 52*k^2 + 46*k - 6)) * ht
set_option maxHeartbeats 0 in
lemma cm_r9 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_gam k t^2 - e_gam k t + 4 = 0 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (36*k^6*t^2 + 60*k^5*t^2 + 256*k^4*t^2 - 112*k^3*t^2 - 336*k^2*t^2 + 284*k*t^2 + 376*t^2) * hk + (t*(-6*k^7 - 8*k^6 - 42*k^5 + 30*k^4 + 30*k^3 - 52*k^2 - 46*k - 34) - 4) * ht
set_option maxHeartbeats 0 in
lemma cm_r10 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ikp k t*(e_ka k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-13000*k^6*t^5 + 10625*k^5*t^5 - 75250*k^4*t^5 + 242750*k^3*t^5 - 218500*k^2*t^5 - 68500*k*t^5 + 175625*t^5) * hk + (t^4*(-1625*k^7 - 500*k^6 - 10375*k^5 + 18750*k^4 - 8750*k^3 - 12625*k^2 + 2750*k + 7375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r11 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ikm k t*(1 - e_ka k t) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (7000*k^6*t^5 - 1875*k^5*t^5 + 42500*k^4*t^5 - 108000*k^3*t^5 + 74250*k^2*t^5 + 23250*k*t^5 - 68125*t^5) * hk + (t^4*(-875*k^7 - 750*k^6 - 6375*k^5 + 6250*k^4 - 3750*k^3 - 4875*k^2 + 1000*k + 10375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r12 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_py k t = e_ikm k t*e_ka k t^2*(e_ka k t + 1) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (448000*k^20*t^7 - 232000*k^19*t^7 + 7797000*k^18*t^7 - 23013875*k^17*t^7 + 62346250*k^16*t^7 - 236527875*k^15*t^7 + 543634250*k^14*t^7 - 955703750*k^13*t^7 - 56000*k^13*t^6 + 1855948875*k^12*t^7 + 22000*k^12*t^6 - 2741341250*k^11*t^7 - 656875*k^11*t^6 + 1130326875*k^10*t^7 + 1830875*k^10*t^6 + 2406613500*k^9*t^7 - 3189500*k^9*t^6 - 1859496500*k^8*t^7 + 9410000*k^8*t^6 - 3254948625*k^7*t^7 - 17596500*k^7*t^6 + 4105751250*k^6*t^7 + 10668750*k^6*t^6 + 1263827375*k^5*t^7 + 10876750*k^5*t^6 - 3216109750*k^4*t^7 - 12354000*k^4*t^6 - 460545750*k^3*t^7 - 8438500*k^3*t^6 + 1981830625*k^2*t^7 + 13369000*k^2*t^6 + 46118750*k*t^7 + 1283125*k*t^6 - 791859375*t^7 - 7153125*t^6) * hk + (t^6*(-8487500*k^7 + 2225000*k^6 - 45737500*k^5 + 136625000*k^4 - 55375000*k^3 - 85287500*k^2 + 19200000*k + 111337500) + t^5*(-937500*k^7 + 225000*k^6 - 5087500*k^5 + 14925000*k^4 - 6075000*k^3 - 9337500*k^2 + 2100000*k + 12187500) + t^4*(-93750*k^7 + 22500*k^6 - 508750*k^5 + 1492500*k^4 - 607500*k^3 - 933750*k^2 + 210000*k + 1218750) + t^3*(-9375*k^7 + 2250*k^6 - 50875*k^5 + 149250*k^4 - 60750*k^3 - 93375*k^2 + 21000*k + 121875)) * ht
set_option maxHeartbeats 0 in
lemma cm_r13 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ikp k t^2*e_im k t*e_ka k t*k^2*(1 - e_ka k t)^2*(k + 1) = -1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-845000000000*k^37*t^15 - 1893125000000*k^36*t^15 - 27070234375000*k^35*t^15 + 1004150390625*k^34*t^15 - 253687783203125*k^33*t^15 + 723229736328125*k^32*t^15 - 1681014560546875*k^31*t^15 + 6755437412109375*k^30*t^15 - 211250000000*k^30*t^14 - 16154989960937500*k^29*t^15 - 499687500000*k^29*t^14 + 29953818144531250*k^28*t^15 - 5641738281250*k^28*t^14 - 70889686640625000*k^27*t^15 - 812187500000*k^27*t^14 + 124936820380859375*k^26*t^15 - 37963691406250*k^26*t^14 - 105281926396484375*k^25*t^15 + 101134375000000*k^25*t^14 + 77822743154296875*k^24*t^15 - 166689902343750*k^24*t^14 - 56762073583984375*k^23*t^15 + 584789140625000*k^23*t^14 - 13203125000*k^23*t^13 - 459684585634765625*k^22*t^15 - 1283936152343750*k^22*t^14 - 32880859375*k^22*t^13 + 1135610465449218750*k^21*t^15 + 1198018750000000*k^21*t^14 - 282451171875*k^21*t^13 - 37456773066406250*k^20*t^15 - 1587973593750000*k^20*t^14 - 99160156250*k^20*t^13 - 1952264106718750000*k^19*t^15 + 2730524296875000*k^19*t^14 - 1207031250000*k^19*t^13 + 437497596562500000*k^18*t^15 + 4239325429687500*k^18*t^14 + 2821962890625*k^18*t^13 + 2767529970546875000*k^17*t^15 - 15220191015625000*k^17*t^14 - 2713593750000*k^17*t^13 - 474948755917968750*k^16*t^15 + 3778280195312500*k^16*t^14 + 5307490234375*k^16*t^13 - 3752798418261718750*k^15*t^15 + 20073614843750000*k^15*t^14 - 14493867187500*k^15*t^13 + 493541481162109375*k^14*t^15 - 4727609101562500*k^14*t^14 - 7229394531250*k^14*t^13 + 4174821735478515625*k^13*t^15 - 24397245000000000*k^13*t^14 + 47397177734375*k^13*t^13 - 399449138876953125*k^12*t^15 - 1007552460937500*k^12*t^14 - 15889746093750*k^12*t^13 - 3800853379794921875*k^11*t^15 + 32214150625000000*k^11*t^14 - 44168486328125*k^11*t^13 + 330074362685546875*k^10*t^15 + 1755362031250000*k^10*t^14 + 5484433593750*k^10*t^13 + 2534071077617187500*k^9*t^15 - 29917076328125000*k^9*t^14 + 51603476562500*k^9*t^13 - 144419004707031250*k^8*t^15 - 2201853847656250*k^8*t^14 + 29234716796875*k^8*t^13 - 1120792200156250000*k^7*t^15 + 17972926640625000*k^7*t^14 - 57948710937500*k^7*t^13 + 11079808818359375*k^6*t^15 + 717555683593750*k^6*t^14 - 8065849609375*k^6*t^13 + 282914184423828125*k^5*t^15 - 7101937968750000*k^5*t^14 + 43329375000000*k^5*t^13 + 31938009033203125*k^4*t^15 - 1296443652343750*k^4*t^14 + 9143964843750*k^4*t^13 + 58943465576171875*k^3*t^15 - 1073771484375000*k^3*t^14 + 5372314453125*k^3*t^13 + 48067340087890625*k^2*t^15 - 1024772949218750*k^2*t^14 + 5199462890625*k^2*t^13 + 1256250000000000*k*t^15 - 23750000000000*k*t^14 - 187500000000*k*t^13 + 1131250000000000*t^15 - 18750000000000*t^14 + 562500000000*t^13) * hk + (t^14*(15625000000000*k^7 + 18750000000000*k^6 + 123125000000000*k^5 - 68750000000000*k^4 + 56250000000000*k^3 + 65625000000000*k^2 - 12500000000000*k - 113125000000000) + t^13*(187500000000*k^7 - 375000000000*k^6 + 437500000000*k^5 - 5625000000000*k^4 + 1875000000000*k^3 + 3187500000000*k^2 - 750000000000*k - 9437500000000) - 1000000000000*t^12 - 100000000000*t^11 - 10000000000*t^10 - 1000000000*t^9 - 100000000*t^8 - 10000000*t^7 - 1000000*t^6 - 100000*t^5 - 10000*t^4 - 1000*t^3 - 100*t^2 - 10*t - 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r14 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_py k t*e_yi k t = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (10546875*k^6*t^6 - 8390625*k^5*t^6 + 55125000*k^4*t^6 - 190656250*k^3*t^6 + 169875000*k^2*t^6 + 51546875*k*t^6 - 138109375*t^6) * hk + (100000*t^5 + 10000*t^4 + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r15 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ei k t*(e_px k t*e_py k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (29296875*k^13*t^8 - 24609375*k^12*t^8 + 338984375*k^11*t^8 - 1110234375*k^10*t^8 + 1983375000*k^9*t^8 - 5333531250*k^8*t^8 + 10943031250*k^7*t^8 - 7630531250*k^6*t^8 - 6864218750*k^5*t^8 + 12011500000*k^4*t^8 - 2537078125*k^3*t^8 - 3303296875*k^2*t^8 + 949984375*k*t^8 - 416921875*t^8) * hk + (t^7*(-500000*k^7 - 2900000*k^5 + 7000000*k^4 - 3000000*k^3 - 4500000*k^2 + 1000000*k + 9700000) + t^6*(-50000*k^7 - 290000*k^5 + 700000*k^4 - 300000*k^3 - 450000*k^2 + 100000*k + 970000) + t^5*(-5000*k^7 - 29000*k^5 + 70000*k^4 - 30000*k^3 - 45000*k^2 + 10000*k + 97000) + t^4*(-500*k^7 - 2900*k^5 + 7000*k^4 - 3000*k^3 - 4500*k^2 + 1000*k + 9700) + t^3*(-50*k^7 - 290*k^5 + 700*k^4 - 300*k^3 - 450*k^2 + 100*k + 970) + t^2*(-5*k^7 - 29*k^5 + 70*k^4 - 30*k^3 - 45*k^2 + 10*k + 97) + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_r16 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    -22*e_px k t*e_py k t + (e_px k t + e_py k t)*(-e_px k t*e_py k t + 1) = -4*(e_px k t*e_py k t + 1)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (137329101562500*k^20*t^12 - 93383789062500*k^19*t^12 + 2412451171875000*k^18*t^12 - 7450898437500000*k^17*t^12 + 20317208007812500*k^16*t^12 - 75767779296875000*k^15*t^12 + 178038045898437500*k^14*t^12 - 316012800781250000*k^13*t^12 - 58593750000*k^13*t^9 + 604975927734375000*k^12*t^12 + 60937500000*k^12*t^9 - 890410286132812500*k^11*t^12 - 670234375000*k^11*t^9 + 355611982421875000*k^10*t^12 + 2367078125000*k^10*t^9 + 907524403320312500*k^9*t^12 - 4190437500000*k^9*t^9 - 1045959314453125000*k^8*t^12 + 11039468750000*k^8*t^9 - 368898019531250000*k^7*t^12 - 23404250000000*k^7*t^9 + 995012194335937500*k^6*t^12 + 17647656250000*k^6*t^9 - 82031250*k^6*t^6 - 8278439453125000*k^5*t^12 + 13925187500000*k^5*t^9 + 68906250*k^5*t^6 - 594953643554687500*k^4*t^12 - 22099312500000*k^4*t^9 - 473375000*k^4*t^6 + 208105000000000000*k^3*t^12 - 8791562500000*k^3*t^9 + 1560562500*k^3*t^6 + 98112677734375000*k^2*t^12 + 19493312500000*k^2*t^9 - 1351000000*k^2*t^6 - 46943045898437500*k*t^12 + 1732140625000*k*t^9 - 419781250*k*t^6 + 41966391601562500*t^12 - 9104265625000*t^9 + 1099218750*t^6) * hk + (t^11*(-26350000000000*k^7 + 8400000000000*k^6 - 139450000000000*k^5 + 436100000000000*k^4 - 174900000000000*k^3 - 270750000000000*k^2 + 61100000000000*k + 352250000000000) + t^10*(-2635000000000*k^7 + 840000000000*k^6 - 13945000000000*k^5 + 43610000000000*k^4 - 17490000000000*k^3 - 27075000000000*k^2 + 6110000000000*k + 35225000000000) + t^9*(-263500000000*k^7 + 84000000000*k^6 - 1394500000000*k^5 + 4361000000000*k^4 - 1749000000000*k^3 - 2707500000000*k^2 + 611000000000*k + 3522500000000) + t^8*(1975000000*k^7 - 850000000*k^6 + 10075000000*k^5 - 34450000000*k^4 + 13550000000*k^3 + 21175000000*k^2 - 4800000000*k - 27675000000) + t^7*(197500000*k^7 - 85000000*k^6 + 1007500000*k^5 - 3445000000*k^4 + 1355000000*k^3 + 2117500000*k^2 - 480000000*k - 2767500000) + t^6*(19750000*k^7 - 8500000*k^6 + 100750000*k^5 - 344500000*k^4 + 135500000*k^3 + 211750000*k^2 - 48000000*k - 276750000) + t^5*(-1000000*k^7 + 200000*k^6 - 5500000*k^5 + 15600000*k^4 - 6400000*k^3 - 9800000*k^2 + 2200000*k + 11700000) + t^4*(-100000*k^7 + 20000*k^6 - 550000*k^5 + 1560000*k^4 - 640000*k^3 - 980000*k^2 + 220000*k + 1170000) + t^3*(-10000*k^7 + 2000*k^6 - 55000*k^5 + 156000*k^4 - 64000*k^3 - 98000*k^2 + 22000*k + 117000) - 400*t^2 - 40*t - 4) * ht
set_option maxHeartbeats 0 in
lemma cm_r17 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (-e_px k t + e_py k t)^2 = 20*(e_px k t*e_py k t + 1)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-686645507812500*k^20*t^12 + 466918945312500*k^19*t^12 - 12062255859375000*k^18*t^12 + 37254492187500000*k^17*t^12 - 101586040039062500*k^16*t^12 + 378838896484375000*k^15*t^12 - 890190229492187500*k^14*t^12 + 1580064003906250000*k^13*t^12 - 3024879638671875000*k^12*t^12 + 4452051430664062500*k^11*t^12 - 1778059912109375000*k^10*t^12 - 4537622016601562500*k^9*t^12 + 5229796572265625000*k^8*t^12 + 1844490097656250000*k^7*t^12 - 4975060971679687500*k^6*t^12 - 157812500*k^6*t^6 + 41392197265625000*k^5*t^12 + 76562500*k^5*t^6 + 2974768217773437500*k^4*t^12 - 943750000*k^4*t^6 - 1040525000000000000*k^3*t^12 + 2700625000*k^3*t^6 - 490563388671875000*k^2*t^12 - 1901000000*k^2*t^6 + 234715229492187500*k*t^12 - 584312500*k*t^6 - 209831958007812500*t^12 + 1700687500*t^6) * hk + (t^11*(131750000000000*k^7 - 42000000000000*k^6 + 697250000000000*k^5 - 2180500000000000*k^4 + 874500000000000*k^3 + 1353750000000000*k^2 - 305500000000000*k - 1761250000000000) + t^10*(13175000000000*k^7 - 4200000000000*k^6 + 69725000000000*k^5 - 218050000000000*k^4 + 87450000000000*k^3 + 135375000000000*k^2 - 30550000000000*k - 176125000000000) + t^9*(1317500000000*k^7 - 420000000000*k^6 + 6972500000000*k^5 - 21805000000000*k^4 + 8745000000000*k^3 + 13537500000000*k^2 - 3055000000000*k - 17612500000000) + t^8*(131750000000*k^7 - 42000000000*k^6 + 697250000000*k^5 - 2180500000000*k^4 + 874500000000*k^3 + 1353750000000*k^2 - 305500000000*k - 1761250000000) + t^7*(13175000000*k^7 - 4200000000*k^6 + 69725000000*k^5 - 218050000000*k^4 + 87450000000*k^3 + 135375000000*k^2 - 30550000000*k - 176125000000) + t^6*(1317500000*k^7 - 420000000*k^6 + 6972500000*k^5 - 21805000000*k^4 + 8745000000*k^3 + 13537500000*k^2 - 3055000000*k - 17612500000) + 2000000*t^5 + 200000*t^4 + 20000*t^3 + 2000*t^2 + 200*t + 20) * ht
end CM
end OMA.H4
end
section
namespace OMA.H4
section CM2
variable {B : Type*} [CommRing B]
def f_ik (k t : B) : B := (1 - 7 * k - 7 * k ^ 2 + 7 * k ^ 4 - 7 * k ^ 5 - 1 * k ^ 6 - 1 * k ^ 7)
def f_ix (k t : B) : B := t ^ 3 * (3875 + 750 * k - 3125 * k ^ 2 - 1750 * k ^ 3 + 5750 * k ^ 4 + 125 * k ^ 5 + 500 * k ^ 6 - 125 * k ^ 7)
def f_iL (k t : B) : B := t ^ 4 * (2375 + 15325 * k + 12100 * k ^ 2 - 2250 * k ^ 3 - 9500 * k ^ 4 + 13125 * k ^ 5 + 2225 * k ^ 6 + 1800 * k ^ 7)
def f_iL1 (k t : B) : B := t ^ 4 * (-325 - 5325 * k + 3450 * k ^ 2 - 1750 * k ^ 3 + 500 * k ^ 4 - 1475 * k ^ 5 - 225 * k ^ 6 - 150 * k ^ 7)
def f_iLk (k t : B) : B := t ^ 4 * (275 - 525 * k + 2450 * k ^ 2 + 1750 * k ^ 3 - 3500 * k ^ 4 + 2325 * k ^ 5 + 175 * k ^ 6 + 350 * k ^ 7)
set_option maxHeartbeats 0 in
lemma cm_s1 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    f_ik k t*k = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk] at hk ⊢
  linear_combination (-1) * hk + (0) * ht
set_option maxHeartbeats 0 in
lemma cm_s2 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_px k t*f_ix k t = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk] at hk ⊢
  linear_combination (-78125*k^6*t^6 + 359375*k^5*t^6 - 125000*k^4*t^6 + 3593750*k^3*t^6 - 3125000*k^2*t^6 - 828125*k*t^6 + 2390625*t^6) * hk + (100000*t^5 + 10000*t^4 + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_s3 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    f_iL k t*(-k^2 - 4*k + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk] at hk ⊢
  linear_combination (-1800*k*t^4 - 7625*t^4) * hk + (1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_s4 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    f_iL1 k t*(-e_kp k t^2 - 4*e_kp k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk] at hk ⊢
  linear_combination (600*k^13*t^6 + 900*k^12*t^6 + 9650*k^11*t^6 - 4025*k^10*t^6 + 39150*k^9*t^6 - 83150*k^8*t^6 + 172450*k^7*t^6 - 116850*k^6*t^6 - 1200*k^6*t^5 + 385300*k^5*t^6 - 1200*k^5*t^5 - 381450*k^4*t^6 - 10900*k^4*t^5 + 134550*k^3*t^6 + 9300*k^3*t^5 + 226050*k^2*t^6 - 18100*k^2*t^5 + 343200*k*t^6 + 26300*k*t^5 - 206175*t^6 - 68300*t^5) * hk + (t^5*(-3500*k^7 - 2750*k^6 - 25250*k^5 + 25000*k^4 - 22500*k^3 - 39500*k^2 - 21750*k + 23250) + t^4*(150*k^7 + 225*k^6 + 1475*k^5 - 500*k^4 + 1750*k^3 - 3450*k^2 + 5325*k + 10325) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_s5 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    f_iLk k t*(-e_ka k t^2 - 4*e_ka k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk] at hk ⊢
  linear_combination (-22400*k^13*t^6 + 16800*k^12*t^6 - 258350*k^11*t^6 + 822475*k^10*t^6 - 1461750*k^9*t^6 + 3973750*k^8*t^6 - 8066950*k^7*t^6 + 5747550*k^6*t^6 + 11200*k^6*t^5 + 4861700*k^5*t^6 - 7000*k^5*t^5 - 7167750*k^4*t^6 + 65300*k^4*t^5 - 3084150*k^3*t^6 - 195700*k^3*t^5 + 6564650*k^2*t^6 + 164100*k^2*t^5 + 593000*k*t^6 + 51300*k*t^5 - 3134375*t^6 - 136500*t^5) * hk + (t^5*(-6500*k^7 - 750*k^6 - 39250*k^5 + 85000*k^4 - 37500*k^3 - 55500*k^2 + 12250*k + 65250) + t^4*(-350*k^7 - 175*k^6 - 2325*k^5 + 3500*k^4 - 1750*k^3 - 2450*k^2 + 525*k + 9725) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
set_option maxHeartbeats 0 in
lemma cm_s6 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    -4*e_gam k t*(-e_kp k t^2 + e_kp k t + 1)*(-k^2 + k + 1) = (1 - e_gam k t)*(-e_kp k t^2 - 4*e_kp k t + 1)*(-k^2 - 4*k + 1) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk] at hk ⊢
  linear_combination (72*k^15*t^3 - 96*k^14*t^3 + 626*k^13*t^3 - 3318*k^12*t^3 + 3230*k^11*t^3 - 11640*k^10*t^3 + 23836*k^9*t^3 - 10296*k^8*t^3 + 92*k^8*t^2 - 51272*k^7*t^3 + 208*k^7*t^2 + 8330*k^6*t^3 + 611*k^6*t^2 + 62806*k^5*t^3 + 15*k^5*t^2 - 28284*k^4*t^3 - 1656*k^4*t^2 - 74766*k^3*t^3 + 1946*k^3*t^2 - 14682*k^2*t^3 + 3172*k^2*t^2 + 27060*k*t^3 - 685*k*t^2 - 10*k*t + 9658*t^3 - 1791*t^2 + 70*t) * hk + (-k^2 - 4*k + t^2*(160*k^7 + 440*k^6 + 1540*k^5 + 700*k^4 - 2200*k^3 - 4480*k^2 - 3020*k - 820) + t*(-16*k^7 - 14*k^6 - 134*k^5 + 80*k^4 - 180*k^3 - 192*k^2 + 2*k + 62) + 1) * ht
end CM2
end OMA.H4
end
section
namespace OMA.H4
section CM3
variable {B : Type*} [CommRing B]
set_option maxHeartbeats 0 in
lemma b12t2_Om_eq (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    t ^ 1 * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7) = Mu (e_ka k t) (e_ikm k t) * Mu k (e_im k t) * (-(Xi (e_ka k t) (e_ikp k t))) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (-47320000000000000 * k ^ 57 * t ^ 21 - 182065000000000000 * k ^ 56 * t ^ 21 - 2582753750000000000 * k ^ 55 * t ^ 21 - 3802767031250000000 * k ^ 54 * t ^ 21 - 45232288701171875000 * k ^ 53 * t ^ 21 + 43661600399169921875 * k ^ 52 * t ^ 21 - 402472878823242187500 * k ^ 51 * t ^ 21 + 1627956429606933593750 * k ^ 50 * t ^ 21 - 4269221789189453125000 * k ^ 49 * t ^ 21 + 16866880743228759765625 * k ^ 48 * t ^ 21 - 50058092055820312500000 * k ^ 47 * t ^ 21 + 126285047738674316406250 * k ^ 46 * t ^ 21 - 351381161395534667968750 * k ^ 45 * t ^ 21 + 839469043038050537109375 * k ^ 44 * t ^ 21 - 1683492607758674316406250 * k ^ 43 * t ^ 21 + 1478750000000000 * k ^ 43 * t ^ 19 + 3448750703580163574218750 * k ^ 42 * t ^ 21 + 6059218750000000 * k ^ 42 * t ^ 19 - 6222111343899645996093750 * k ^ 41 * t ^ 21 + 65566816406250000 * k ^ 41 * t ^ 19 + 8127663561646983642578125 * k ^ 40 * t ^ 21 + 113409279785156250 * k ^ 40 * t ^ 19 - 9071437399421745605468750 * k ^ 39 * t ^ 21 + 822689252929687500 * k ^ 39 * t ^ 19 + 7899922943916562500000000 * k ^ 38 * t ^ 21 - 443597702636718750 * k ^ 38 * t ^ 19 + 10311953720460407714843750 * k ^ 37 * t ^ 21 + 4109932695312500000 * k ^ 37 * t ^ 19 - 45085691975847680664062500 * k ^ 36 * t ^ 21 - 16116989682617187500 * k ^ 36 * t ^ 19 + 51210469816064404296875000 * k ^ 35 * t ^ 21 + 29007904858398437500 * k ^ 35 * t ^ 19 - 38334909435932155761718750 * k ^ 34 * t ^ 21 - 87851576074218750000 * k ^ 34 * t ^ 19 + 54538798935544638671875000 * k ^ 33 * t ^ 21 + 236294543544921875000 * k ^ 33 * t ^ 19 + 86395117745838525390625000 * k ^ 32 * t ^ 21 - 354578345671386718750 * k ^ 32 * t ^ 19 - 433664931268673955078125000 * k ^ 31 * t ^ 21 + 598408518666992187500 * k ^ 31 * t ^ 19 + 160403619706071528320312500 * k ^ 30 * t ^ 21 - 1184643148632812500000 * k ^ 30 * t ^ 19 + 969246256948482502441406250 * k ^ 29 * t ^ 21 + 586809027539062500000 * k ^ 29 * t ^ 19 - 11552734375000 * k ^ 29 * t ^ 17 - 778792863881011618652343750 * k ^ 28 * t ^ 21 + 1482300617160644531250 * k ^ 28 * t ^ 19 - 50225830078125 * k ^ 28 * t ^ 17 - 1548192391566733625488281250 * k ^ 27 * t ^ 21 - 1765857503100585937500 * k ^ 27 * t ^ 19 - 394648437500000 * k ^ 27 * t ^ 17 + 1724989224683398701171875000 * k ^ 26 * t ^ 21 + 4003996517353515625000 * k ^ 26 * t ^ 19 - 781674804687500 * k ^ 26 * t ^ 17 + 2052204912215339340820312500 * k ^ 25 * t ^ 21 - 13049240053710937500000 * k ^ 25 * t ^ 19 - 3200854492187500 * k ^ 25 * t ^ 17 - 2795062055347187265625000000 * k ^ 24 * t ^ 21 + 3710867852084960937500 * k ^ 24 * t ^ 19 - 265705566406250 * k ^ 24 * t ^ 17 - 2442460277691062553710937500 * k ^ 23 * t ^ 21 + 35746651675322265625000 * k ^ 23 * t ^ 19 - 6029829101562500 * k ^ 23 * t ^ 17 + 3795068038408178630371093750 * k ^ 22 * t ^ 21 - 30221324306408691406250 * k ^ 22 * t ^ 19 + 17892570800781250 * k ^ 22 * t ^ 17 + 2590101072175143510742187500 * k ^ 21 * t ^ 21 - 50658572261855468750000 * k ^ 21 * t ^ 19 - 21921086425781250 * k ^ 21 * t ^ 17 - 4456664825500904851074218750 * k ^ 20 * t ^ 21 + 56341533702246093750000 * k ^ 20 * t ^ 19 - 9850682373046875 * k ^ 20 * t ^ 17 - 2365059100495849143066406250 * k ^ 19 * t ^ 21 + 66855731660600585937500 * k ^ 19 * t ^ 19 - 46192170410156250 * k ^ 19 * t ^ 17 + 4479929758718478330078125000 * k ^ 18 * t ^ 21 - 77865962167424316406250 * k ^ 18 * t ^ 19 - 14245795898437500 * k ^ 18 * t ^ 17 + 1837423664809940246582031250 * k ^ 17 * t ^ 21 - 83945454997822265625000 * k ^ 17 * t ^ 19 + 340401987304687500 * k ^ 17 * t ^ 17 - 3808642689029246362304687500 * k ^ 16 * t ^ 21 + 95246751740375976562500 * k ^ 16 * t ^ 19 - 257961342773437500 * k ^ 16 * t ^ 17 - 1209460801119068935546875000 * k ^ 15 * t ^ 21 + 90968901150249023437500 * k ^ 15 * t ^ 19 - 505911845703125000 * k ^ 15 * t ^ 17 + 2685201032036493288574218750 * k ^ 14 * t ^ 21 - 100250618394892578125000 * k ^ 14 * t ^ 19 + 581441433105468750 * k ^ 14 * t ^ 17 + 683464154666434199218750000 * k ^ 13 * t ^ 21 - 79688280774951171875000 * k ^ 13 * t ^ 19 + 537573454589843750 * k ^ 13 * t ^ 17 - 1535386496505137283935546875 * k ^ 12 * t ^ 21 + 87209377357370605468750 * k ^ 12 * t ^ 19 - 405173623046875000 * k ^ 12 * t ^ 17 - 338144142134900073242187500 * k ^ 11 * t ^ 21 + 53942101896870117187500 * k ^ 11 * t ^ 19 - 633207905273437500 * k ^ 11 * t ^ 17 + 683734501737449499511718750 * k ^ 10 * t ^ 21 - 58597882912646484375000 * k ^ 10 * t ^ 19 + 473634133300781250 * k ^ 10 * t ^ 17 + 142502146099550544433593750 * k ^ 9 * t ^ 21 - 28935966232939453125000 * k ^ 9 * t ^ 19 + 933280051269531250 * k ^ 9 * t ^ 17 - 216296099805063377685546875 * k ^ 8 * t ^ 21 + 26923033735622558593750 * k ^ 8 * t ^ 19 - 355523460693359375 * k ^ 8 * t ^ 17 - 42905574861869645996093750 * k ^ 7 * t ^ 21 + 10406638636977539062500 * k ^ 7 * t ^ 19 - 414285883789062500 * k ^ 7 * t ^ 17 + 39583024927034636230468750 * k ^ 6 * t ^ 21 - 8702698921093750000000 * k ^ 6 * t ^ 19 + 426222451171875000 * k ^ 6 * t ^ 17 + 5117920016254162597656250 * k ^ 5 * t ^ 21 - 3292791330615234375000 * k ^ 5 * t ^ 19 + 266222543945312500 * k ^ 5 * t ^ 17 + 1827161316674957275390625 * k ^ 4 * t ^ 21 - 254630661977539062500 * k ^ 4 * t ^ 19 + 16389096679687500 * k ^ 4 * t ^ 17 + 5910065083274841308593750 * k ^ 3 * t ^ 21 - 982473936572265625000 * k ^ 3 * t ^ 19 + 37232243652343750 * k ^ 3 * t ^ 17 + 871682569992065429687500 * k ^ 2 * t ^ 21 - 203459786071777343750 * k ^ 2 * t ^ 19 + 10855437011718750 * k ^ 2 * t ^ 17 - 665326927268981933593750 * k * t ^ 21 + 146214659423828125000 * k * t ^ 19 - 2335754394531250 * k * t ^ 17 - 117447298641204833984375 * t ^ 21 + 27539567565917968750 * t ^ 19 - 2301361083984375 * t ^ 17) * hk + (t ^ 20 * (-2788750000000000000000 * k ^ 7 - 4211250000000000000000 * k ^ 6 - 21000000000000000000000 * k ^ 5 + 9562500000000000000000 * k ^ 4 + 9562500000000000000000 * k ^ 3 - 18821250000000000000000 * k ^ 2 - 30178750000000000000000 * k - 7000000000000000000000) + t ^ 19 * (-278875000000000000000 * k ^ 7 - 421125000000000000000 * k ^ 6 - 2100000000000000000000 * k ^ 5 + 956250000000000000000 * k ^ 4 + 956250000000000000000 * k ^ 3 - 1882125000000000000000 * k ^ 2 - 3017875000000000000000 * k - 700000000000000000000) + t ^ 18 * (-27412500000000000000 * k ^ 7 - 41187500000000000000 * k ^ 6 - 205800000000000000000 * k ^ 5 + 96375000000000000000 * k ^ 4 + 96375000000000000000 * k ^ 3 - 183887500000000000000 * k ^ 2 - 296312500000000000000 * k - 68600000000000000000) + t ^ 17 * (-2741250000000000000 * k ^ 7 - 4118750000000000000 * k ^ 6 - 20580000000000000000 * k ^ 5 + 9637500000000000000 * k ^ 4 + 9637500000000000000 * k ^ 3 - 18388750000000000000 * k ^ 2 - 29631250000000000000 * k - 6860000000000000000) + t ^ 16 * (-274000000000000000 * k ^ 7 - 412000000000000000 * k ^ 6 - 2058000000000000000 * k ^ 5 + 960000000000000000 * k ^ 4 + 960000000000000000 * k ^ 3 - 1838000000000000000 * k ^ 2 - 2964000000000000000 * k - 686000000000000000) + t ^ 15 * (-27400000000000000 * k ^ 7 - 41200000000000000 * k ^ 6 - 205800000000000000 * k ^ 5 + 96000000000000000 * k ^ 4 + 96000000000000000 * k ^ 3 - 183800000000000000 * k ^ 2 - 296400000000000000 * k - 68600000000000000) + t ^ 14 * (-2740000000000000 * k ^ 7 - 4120000000000000 * k ^ 6 - 20580000000000000 * k ^ 5 + 9600000000000000 * k ^ 4 + 9600000000000000 * k ^ 3 - 18380000000000000 * k ^ 2 - 29640000000000000 * k - 6860000000000000) + t ^ 13 * (-274000000000000 * k ^ 7 - 412000000000000 * k ^ 6 - 2058000000000000 * k ^ 5 + 960000000000000 * k ^ 4 + 960000000000000 * k ^ 3 - 1838000000000000 * k ^ 2 - 2964000000000000 * k - 686000000000000) + t ^ 12 * (-27400000000000 * k ^ 7 - 41200000000000 * k ^ 6 - 205800000000000 * k ^ 5 + 96000000000000 * k ^ 4 + 96000000000000 * k ^ 3 - 183800000000000 * k ^ 2 - 296400000000000 * k - 68600000000000) + t ^ 11 * (-2740000000000 * k ^ 7 - 4120000000000 * k ^ 6 - 20580000000000 * k ^ 5 + 9600000000000 * k ^ 4 + 9600000000000 * k ^ 3 - 18380000000000 * k ^ 2 - 29640000000000 * k - 6860000000000) + t ^ 10 * (-274000000000 * k ^ 7 - 412000000000 * k ^ 6 - 2058000000000 * k ^ 5 + 960000000000 * k ^ 4 + 960000000000 * k ^ 3 - 1838000000000 * k ^ 2 - 2964000000000 * k - 686000000000) + t ^ 9 * (-27400000000 * k ^ 7 - 41200000000 * k ^ 6 - 205800000000 * k ^ 5 + 96000000000 * k ^ 4 + 96000000000 * k ^ 3 - 183800000000 * k ^ 2 - 296400000000 * k - 68600000000) + t ^ 8 * (-2740000000 * k ^ 7 - 4120000000 * k ^ 6 - 20580000000 * k ^ 5 + 9600000000 * k ^ 4 + 9600000000 * k ^ 3 - 18380000000 * k ^ 2 - 29640000000 * k - 6860000000) + t ^ 7 * (-274000000 * k ^ 7 - 412000000 * k ^ 6 - 2058000000 * k ^ 5 + 960000000 * k ^ 4 + 960000000 * k ^ 3 - 1838000000 * k ^ 2 - 2964000000 * k - 686000000) + t ^ 6 * (-27400000 * k ^ 7 - 41200000 * k ^ 6 - 205800000 * k ^ 5 + 96000000 * k ^ 4 + 96000000 * k ^ 3 - 183800000 * k ^ 2 - 296400000 * k - 68600000) + t ^ 5 * (-2740000 * k ^ 7 - 4120000 * k ^ 6 - 20580000 * k ^ 5 + 9600000 * k ^ 4 + 9600000 * k ^ 3 - 18380000 * k ^ 2 - 29640000 * k - 6860000) + t ^ 4 * (-274000 * k ^ 7 - 412000 * k ^ 6 - 2058000 * k ^ 5 + 960000 * k ^ 4 + 960000 * k ^ 3 - 1838000 * k ^ 2 - 2964000 * k - 686000) + t ^ 3 * (-27400 * k ^ 7 - 41200 * k ^ 6 - 205800 * k ^ 5 + 96000 * k ^ 4 + 96000 * k ^ 3 - 183800 * k ^ 2 - 296400 * k - 68600) + t ^ 2 * (-2740 * k ^ 7 - 4120 * k ^ 6 - 20580 * k ^ 5 + 9600 * k ^ 4 + 9600 * k ^ 3 - 18380 * k ^ 2 - 29640 * k - 6860) + t * (-274 * k ^ 7 - 412 * k ^ 6 - 2058 * k ^ 5 + 960 * k ^ 4 + 960 * k ^ 3 - 1838 * k ^ 2 - 2964 * k - 686)) * ht
set_option maxHeartbeats 0 in
lemma b12t2_Om_inv (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (t ^ 1 * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) * (t ^ 4 * (-875 - 3500 * k + 7375 * k ^ 2 - 58750 * k ^ 3 + 61250 * k ^ 4 - 27625 * k ^ 5 + 750 * k ^ 6 - 4125 * k ^ 7)) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (-1130250 * k ^ 6 * t ^ 5 - 363750 * k ^ 5 * t ^ 5 - 7474000 * k ^ 4 * t ^ 5 + 13013000 * k ^ 3 * t ^ 5 - 7716000 * k ^ 2 * t ^ 5 - 5694750 * k * t ^ 5 - 700250 * t ^ 5) * hk + (10000 * t ^ 4 + 1000 * t ^ 3 + 100 * t ^ 2 + 10 * t + 1) * ht
set_option maxHeartbeats 0 in
lemma b12t2_tau4_x (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (t ^ 3 * (875 * (-f_ik k t) ^ 0 + -1000 * (-f_ik k t) ^ 1 + 4625 * (-f_ik k t) ^ 2 + 3250 * (-f_ik k t) ^ 3 + -6750 * (-f_ik k t) ^ 4 + 4125 * (-f_ik k t) ^ 5 + 250 * (-f_ik k t) ^ 6 + 625 * (-f_ik k t) ^ 7)) * (t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)) = -1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (390625 * k ^ 48 * t ^ 6 + 2500000 * k ^ 47 * t ^ 6 + 25781250 * k ^ 46 * t ^ 6 + 93593750 * k ^ 45 * t ^ 6 + 528046875 * k ^ 44 * t ^ 6 + 1002265625 * k ^ 43 * t ^ 6 + 4460937500 * k ^ 42 * t ^ 6 + 974843750 * k ^ 41 * t ^ 6 + 20139984375 * k ^ 40 * t ^ 6 - 36033187500 * k ^ 39 * t ^ 6 + 118977140625 * k ^ 38 * t ^ 6 - 219196375000 * k ^ 37 * t ^ 6 + 725302562500 * k ^ 36 * t ^ 6 - 1095544406250 * k ^ 35 * t ^ 6 + 2223484843750 * k ^ 34 * t ^ 6 - 3981975890625 * k ^ 33 * t ^ 6 + 5515282984375 * k ^ 32 * t ^ 6 - 4084265781250 * k ^ 31 * t ^ 6 + 6794766265625 * k ^ 30 * t ^ 6 - 5224604734375 * k ^ 29 * t ^ 6 - 6924638000000 * k ^ 28 * t ^ 6 + 6372904265625 * k ^ 27 * t ^ 6 + 34799834203125 * k ^ 26 * t ^ 6 - 30163062515625 * k ^ 25 * t ^ 6 - 44667206875000 * k ^ 24 * t ^ 6 + 50161948515625 * k ^ 23 * t ^ 6 + 68628643750000 * k ^ 22 * t ^ 6 - 65477971890625 * k ^ 21 * t ^ 6 - 68129843328125 * k ^ 20 * t ^ 6 + 68983209218750 * k ^ 19 * t ^ 6 + 71754297625000 * k ^ 18 * t ^ 6 - 49734143968750 * k ^ 17 * t ^ 6 - 52956052171875 * k ^ 16 * t ^ 6 + 33086404343750 * k ^ 15 * t ^ 6 + 40121780125000 * k ^ 14 * t ^ 6 - 9679634968750 * k ^ 13 * t ^ 6 - 17904267218750 * k ^ 12 * t ^ 6 + 3519153734375 * k ^ 11 * t ^ 6 + 8375563671875 * k ^ 10 * t ^ 6 + 1694192656250 * k ^ 9 * t ^ 6 - 628966000000 * k ^ 8 * t ^ 6 + 161450406250 * k ^ 7 * t ^ 6 + 86885312500 * k ^ 6 * t ^ 6 - 77319015625 * k ^ 5 * t ^ 6 - 17235750000 * k ^ 4 * t ^ 6 + 18256140625 * k ^ 3 * t ^ 6 - 3857218750 * k ^ 2 * t ^ 6 + 308250000 * k * t ^ 6 - 6000000 * t ^ 6) * hk + (-100000 * t ^ 5 - 10000 * t ^ 4 - 1000 * t ^ 3 - 100 * t ^ 2 - 10 * t - 1) * ht
set_option maxHeartbeats 0 in
lemma b12t2_tau4_y (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (t ^ 3 * (-121875 * (-f_ik k t) ^ 0 + -21000 * (-f_ik k t) ^ 1 + 93375 * (-f_ik k t) ^ 2 + 60750 * (-f_ik k t) ^ 3 + -149250 * (-f_ik k t) ^ 4 + 50875 * (-f_ik k t) ^ 5 + -2250 * (-f_ik k t) ^ 6 + 9375 * (-f_ik k t) ^ 7)) * (t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7)) = -1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (87890625 * k ^ 48 * t ^ 6 + 506250000 * k ^ 47 * t ^ 6 + 5360156250 * k ^ 46 * t ^ 6 + 16783593750 * k ^ 45 * t ^ 6 + 99769921875 * k ^ 44 * t ^ 6 + 127372265625 * k ^ 43 * t ^ 6 + 742429687500 * k ^ 42 * t ^ 6 - 683838281250 * k ^ 41 * t ^ 6 + 3408568734375 * k ^ 40 * t ^ 6 - 11678130562500 * k ^ 39 * t ^ 6 + 28138337765625 * k ^ 38 * t ^ 6 - 61812450750000 * k ^ 37 * t ^ 6 + 176928080062500 * k ^ 36 * t ^ 6 - 326406088781250 * k ^ 35 * t ^ 6 + 552385048968750 * k ^ 34 * t ^ 6 - 1114049533265625 * k ^ 33 * t ^ 6 + 1589003859109375 * k ^ 32 * t ^ 6 - 1342727962531250 * k ^ 31 * t ^ 6 + 1790665257015625 * k ^ 30 * t ^ 6 - 2572316481609375 * k ^ 29 * t ^ 6 - 841821745625000 * k ^ 28 * t ^ 6 + 1840788574765625 * k ^ 27 * t ^ 6 + 10041014308703125 * k ^ 26 * t ^ 6 - 13433377490765625 * k ^ 25 * t ^ 6 - 13550275831250000 * k ^ 24 * t ^ 6 + 19922528021140625 * k ^ 23 * t ^ 6 + 24517692672250000 * k ^ 22 * t ^ 6 - 33623354778015625 * k ^ 21 * t ^ 6 - 28957509869828125 * k ^ 20 * t ^ 6 + 35172987939218750 * k ^ 19 * t ^ 6 + 34027787360500000 * k ^ 18 * t ^ 6 - 34692900245343750 * k ^ 17 * t ^ 6 - 33012641982046875 * k ^ 16 * t ^ 6 + 22871828504968750 * k ^ 15 * t ^ 6 + 27382111999125000 * k ^ 14 * t ^ 6 - 13268470636343750 * k ^ 13 * t ^ 6 - 19416634724468750 * k ^ 12 * t ^ 6 + 3075686134859375 * k ^ 11 * t ^ 6 + 9840504951421875 * k ^ 10 * t ^ 6 - 85822143968750 * k ^ 9 * t ^ 6 - 4135144118875000 * k ^ 8 * t ^ 6 - 1252508550468750 * k ^ 7 * t ^ 6 + 636560424562500 * k ^ 6 * t ^ 6 + 266631958484375 * k ^ 5 * t ^ 6 - 54324927000000 * k ^ 4 * t ^ 6 - 28280442734375 * k ^ 3 * t ^ 6 + 8391807281250 * k ^ 2 * t ^ 6 - 732072125000 * k * t ^ 6 + 34126000000 * t ^ 6) * hk + (-100000 * t ^ 5 - 10000 * t ^ 4 - 1000 * t ^ 3 - 100 * t ^ 2 - 10 * t - 1) * ht
set_option maxHeartbeats 0 in
lemma b12t2_tau4_Om (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (t ^ 1 * (686 * (-f_ik k t) ^ 0 + 2964 * (-f_ik k t) ^ 1 + 1838 * (-f_ik k t) ^ 2 + -960 * (-f_ik k t) ^ 3 + -960 * (-f_ik k t) ^ 4 + 2058 * (-f_ik k t) ^ 5 + 412 * (-f_ik k t) ^ 6 + 274 * (-f_ik k t) ^ 7)) * (t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7)) = (t ^ 1 * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) * (t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (2568750 * k ^ 48 * t ^ 4 + 14796000 * k ^ 47 * t ^ 4 + 156659500 * k ^ 46 * t ^ 4 + 490528500 * k ^ 45 * t ^ 4 + 2915942250 * k ^ 44 * t ^ 4 + 3722666750 * k ^ 43 * t ^ 4 + 21698745000 * k ^ 42 * t ^ 4 - 19981834500 * k ^ 41 * t ^ 4 + 99642422250 * k ^ 40 * t ^ 4 - 341092343000 * k ^ 39 * t ^ 4 + 822906754750 * k ^ 38 * t ^ 4 - 1803398612000 * k ^ 37 * t ^ 4 + 5172229261000 * k ^ 36 * t ^ 4 - 9521913199500 * k ^ 35 * t ^ 4 + 16103728364500 * k ^ 34 * t ^ 4 - 32467177362750 * k ^ 33 * t ^ 4 + 46137543191250 * k ^ 32 * t ^ 4 - 38469148990500 * k ^ 31 * t ^ 4 + 51060782147750 * k ^ 30 * t ^ 4 - 72273268083250 * k ^ 29 * t ^ 4 - 30125111678000 * k ^ 28 * t ^ 4 + 59579950081250 * k ^ 27 * t ^ 4 + 286843394558250 * k ^ 26 * t ^ 4 - 381361819853250 * k ^ 25 * t ^ 4 - 398436826174500 * k ^ 24 * t ^ 4 + 566017514268750 * k ^ 23 * t ^ 4 + 702614167948000 * k ^ 22 * t ^ 4 - 922285351314750 * k ^ 21 * t ^ 4 - 847330055159250 * k ^ 20 * t ^ 4 + 942068891057000 * k ^ 19 * t ^ 4 + 983758238008500 * k ^ 18 * t ^ 4 - 893696476590000 * k ^ 17 * t ^ 4 - 960723510132750 * k ^ 16 * t ^ 4 + 546734410072000 * k ^ 15 * t ^ 4 + 777066031249000 * k ^ 14 * t ^ 4 - 284946975738000 * k ^ 13 * t ^ 4 - 543228920852000 * k ^ 12 * t ^ 4 + 20353964024750 * k ^ 11 * t ^ 4 + 255501971331750 * k ^ 10 * t ^ 4 + 28450607546000 * k ^ 9 * t ^ 4 - 102207414512000 * k ^ 8 * t ^ 4 - 47454628193000 * k ^ 7 * t ^ 4 + 7019892632750 * k ^ 6 * t ^ 4 + 6845856438500 * k ^ 5 * t ^ 4 - 189220941500 * k ^ 4 * t ^ 4 - 595811985750 * k ^ 3 * t ^ 4 + 106180336500 * k ^ 2 * t ^ 4 - 8182922750 * k * t ^ 4 + 287024750 * t ^ 4) * hk + (0) * ht
set_option maxHeartbeats 0 in
lemma b12t2_P8_kp (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_kp k t ^ 8 + e_kp k t ^ 7 + 7 * e_kp k t ^ 6 - 7 * e_kp k t ^ 5 + 7 * e_kp k t ^ 3 + 7 * e_kp k t ^ 2 - e_kp k t + 1 = 0 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (256 * k ^ 48 * t ^ 8 + 768 * k ^ 47 * t ^ 8 + 12544 * k ^ 46 * t ^ 8 + 11776 * k ^ 45 * t ^ 8 + 218208 * k ^ 44 * t ^ 8 - 226336 * k ^ 43 * t ^ 8 + 2330864 * k ^ 42 * t ^ 8 - 6238528 * k ^ 41 * t ^ 8 - 128 * k ^ 41 * t ^ 7 + 24634481 * k ^ 40 * t ^ 8 - 320 * k ^ 40 * t ^ 7 - 66805385 * k ^ 39 * t ^ 8 - 5280 * k ^ 39 * t ^ 7 + 219917550 * k ^ 38 * t ^ 8 - 2448 * k ^ 38 * t ^ 7 - 528110640 * k ^ 37 * t ^ 8 - 76120 * k ^ 37 * t ^ 7 + 1363573605 * k ^ 36 * t ^ 8 + 117476 * k ^ 36 * t ^ 7 - 3056422730 * k ^ 35 * t ^ 8 - 722542 * k ^ 35 * t ^ 7 + 6438868955 * k ^ 34 * t ^ 8 + 2033485 * k ^ 34 * t ^ 7 + 448 * k ^ 34 * t ^ 6 - 11599598412 * k ^ 33 * t ^ 8 - 7009284 * k ^ 33 * t ^ 7 + 896 * k ^ 33 * t ^ 6 + 20981989214 * k ^ 32 * t ^ 8 + 16787370 * k ^ 32 * t ^ 7 + 15120 * k ^ 32 * t ^ 6 - 31279365673 * k ^ 31 * t ^ 8 - 49618262 * k ^ 31 * t ^ 7 - 336 * k ^ 31 * t ^ 6 + 39967575508 * k ^ 30 * t ^ 8 + 106815699 * k ^ 30 * t ^ 7 + 175028 * k ^ 30 * t ^ 6 - 45582362581 * k ^ 29 * t ^ 8 - 227487400 * k ^ 29 * t ^ 7 - 355152 * k ^ 29 * t ^ 6 + 57688761842 * k ^ 28 * t ^ 8 + 431108898 * k ^ 28 * t ^ 7 + 1475271 * k ^ 28 * t ^ 6 - 43291444948 * k ^ 27 * t ^ 8 - 772791370 * k ^ 27 * t ^ 7 - 3981425 * k ^ 27 * t ^ 6 + 224 * k ^ 27 * t ^ 5 + 39690234241 * k ^ 26 * t ^ 8 + 996219280 * k ^ 26 * t ^ 7 + 12386829 * k ^ 26 * t ^ 6 + 336 * k ^ 26 * t ^ 5 - 126643903282 * k ^ 25 * t ^ 8 - 1301924358 * k ^ 25 * t ^ 7 - 24570917 * k ^ 25 * t ^ 6 + 5936 * k ^ 25 * t ^ 5 + 233351325055 * k ^ 24 * t ^ 8 + 1530394685 * k ^ 24 * t ^ 7 + 61016956 * k ^ 24 * t ^ 6 - 3080 * k ^ 24 * t ^ 5 + 787653752 * k ^ 23 * t ^ 8 - 1219320350 * k ^ 23 * t ^ 7 - 114773883 * k ^ 23 * t ^ 6 + 52710 * k ^ 23 * t ^ 5 - 242167229774 * k ^ 22 * t ^ 8 + 38313540 * k ^ 22 * t ^ 7 + 182978425 * k ^ 22 * t ^ 6 - 128919 * k ^ 22 * t ^ 5 - 155877484117 * k ^ 21 * t ^ 8 - 2570301450 * k ^ 21 * t ^ 7 - 229477087 * k ^ 21 * t ^ 6 + 393064 * k ^ 21 * t ^ 5 + 690962601862 * k ^ 20 * t ^ 8 + 6514325515 * k ^ 20 * t ^ 7 + 348971511 * k ^ 20 * t ^ 6 - 879851 * k ^ 20 * t ^ 5 + 41903615941 * k ^ 19 * t ^ 8 - 2730975720 * k ^ 19 * t ^ 7 - 233608452 * k ^ 19 * t ^ 6 + 2513700 * k ^ 19 * t ^ 5 - 761323696702 * k ^ 18 * t ^ 8 - 7785428780 * k ^ 18 * t ^ 7 - 56364994 * k ^ 18 * t ^ 6 - 3827670 * k ^ 18 * t ^ 5 - 161881665112 * k ^ 17 * t ^ 8 - 245606980 * k ^ 17 * t ^ 7 - 118230210 * k ^ 17 * t ^ 6 + 6404566 * k ^ 17 * t ^ 5 + 1072095207599 * k ^ 16 * t ^ 8 + 15483889644 * k ^ 16 * t ^ 7 + 1294092674 * k ^ 16 * t ^ 6 - 9556876 * k ^ 16 * t ^ 5 + 215310027682 * k ^ 15 * t ^ 8 - 5413226690 * k ^ 15 * t ^ 7 - 821955022 * k ^ 15 * t ^ 6 + 10429804 * k ^ 15 * t ^ 5 - 894341841935 * k ^ 14 * t ^ 8 - 17695267945 * k ^ 14 * t ^ 7 - 1100650236 * k ^ 14 * t ^ 6 + 4433380 * k ^ 14 * t ^ 5 - 337944961660 * k ^ 13 * t ^ 8 + 572141664 * k ^ 13 * t ^ 7 + 857394818 * k ^ 13 * t ^ 6 - 2509990 * k ^ 13 * t ^ 5 - 56 * k ^ 13 * t ^ 3 + 764620108530 * k ^ 12 * t ^ 8 + 19063685370 * k ^ 12 * t ^ 7 + 2440557490 * k ^ 12 * t ^ 6 - 25291728 * k ^ 12 * t ^ 5 - 28 * k ^ 12 * t ^ 3 + 387474954565 * k ^ 11 * t ^ 8 - 1228907058 * k ^ 11 * t ^ 7 - 1218869358 * k ^ 11 * t ^ 6 + 35982268 * k ^ 11 * t ^ 5 - 714 * k ^ 11 * t ^ 3 - 373796608780 * k ^ 10 * t ^ 8 - 15920485559 * k ^ 10 * t ^ 7 - 1985728626 * k ^ 10 * t ^ 6 + 24919538 * k ^ 10 * t ^ 5 + 1099 * k ^ 10 * t ^ 3 - 322522063335 * k ^ 9 * t ^ 8 - 4290174160 * k ^ 9 * t ^ 7 + 858339748 * k ^ 9 * t ^ 6 - 24525340 * k ^ 9 * t ^ 5 - 2828 * k ^ 9 * t ^ 3 + 120831714846 * k ^ 8 * t ^ 8 + 9550289402 * k ^ 8 * t ^ 7 + 2400870171 * k ^ 8 * t ^ 6 - 35040250 * k ^ 8 * t ^ 5 + 6384 * k ^ 8 * t ^ 3 + 148039102108 * k ^ 7 * t ^ 8 + 3965453670 * k ^ 7 * t ^ 7 - 136617005 * k ^ 7 * t ^ 6 + 40679618 * k ^ 7 * t ^ 5 - 14140 * k ^ 7 * t ^ 3 - 13340095381 * k ^ 6 * t ^ 8 - 3106244384 * k ^ 6 * t ^ 7 - 1287832511 * k ^ 6 * t ^ 6 + 38165652 * k ^ 6 * t ^ 5 + 1330 * k ^ 6 * t ^ 3 + 28 * k ^ 6 * t ^ 2 - 52944406694 * k ^ 5 * t ^ 8 - 2300495242 * k ^ 5 * t ^ 7 - 302327277 * k ^ 5 * t ^ 6 - 9693908 * k ^ 5 * t ^ 5 + 8232 * k ^ 5 * t ^ 3 - 6395839147 * k ^ 4 * t ^ 8 + 782583935 * k ^ 4 * t ^ 7 + 546432992 * k ^ 4 * t ^ 6 - 26258820 * k ^ 4 * t ^ 5 + 2114 * k ^ 4 * t ^ 3 + 175 * k ^ 4 * t ^ 2 + 3297751984 * k ^ 3 * t ^ 8 + 791341826 * k ^ 3 * t ^ 7 + 176261449 * k ^ 3 * t ^ 6 + 2620240 * k ^ 3 * t ^ 5 - 27538 * k ^ 3 * t ^ 3 - 357 * k ^ 3 * t ^ 2 - 2666673586 * k ^ 2 * t ^ 8 + 236147000 * k ^ 2 * t ^ 7 - 113909355 * k ^ 2 * t ^ 6 + 10097423 * k ^ 2 * t ^ 5 - 5838 * k ^ 2 * t ^ 3 + 315 * k ^ 2 * t ^ 2 + 672562937 * k * t ^ 8 + 195541490 * k * t ^ 7 - 119640899 * k * t ^ 6 + 2790452 * k * t ^ 5 + 8386 * k * t ^ 3 + 385 * k * t ^ 2 + 10263046721 * t ^ 8 + 201782969 * t ^ 7 - 88679913 * t ^ 6 - 2863343 * t ^ 5 + 4403 * t ^ 3 + 147 * t ^ 2) * hk + (t ^ 7 * (1664000000 * k ^ 7 + 3392000000 * k ^ 6 + 14334000000 * k ^ 5 + 760000000 * k ^ 4 - 8700000000 * k ^ 3 - 6512000000 * k ^ 2 + 894000000 * k - 1022000000) + t ^ 6 * (155200000 * k ^ 7 + 277100000 * k ^ 6 + 1222300000 * k ^ 5 - 369000000 * k ^ 4 - 1219000000 * k ^ 3 - 769600000 * k ^ 2 + 83700000 * k - 121900000) + t ^ 5 * (4600000 * k ^ 7 + 10350000 * k ^ 6 + 43550000 * k ^ 5 + 16300000 * k ^ 4 - 1500000 * k ^ 3 - 1500000 * k ^ 2 + 7250000 * k - 2950000) + t ^ 4 * (110000 * k ^ 7 + 160000 * k ^ 6 + 820000 * k ^ 5 - 470000 * k ^ 4 - 500000 * k ^ 3 + 200000 * k ^ 2 + 550000 * k - 50000) + t ^ 3 * (11000 * k ^ 7 + 16000 * k ^ 6 + 82000 * k ^ 5 - 47000 * k ^ 4 - 50000 * k ^ 3 + 20000 * k ^ 2 + 55000 * k - 5000) + t ^ 2 * (260 * k ^ 7 + 130 * k ^ 6 + 1410 * k ^ 5 - 3300 * k ^ 4 - 1500 * k ^ 3 + 1720 * k ^ 2 + 2210 * k - 430) + t * (-2 * k ^ 7 - k ^ 6 - 13 * k ^ 5 + 20 * k ^ 4 - 10 * k ^ 3 - 24 * k ^ 2 - 17 * k - 1) - 1) * ht
set_option maxHeartbeats 0 in
lemma b12t2_P8_t8 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) ^ 8 + (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) ^ 7 + 7 * (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) ^ 6 - 7 * (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) ^ 5 + 7 * (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) ^ 3 + 7 * (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) ^ 2 - (t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)) + 1 = 0 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei, f_ik, f_ix, f_iL, f_iL1, f_iLk, Mu, Xi, Xi2] at hk ⊢
  linear_combination (256 * k ^ 48 * t ^ 8 + 768 * k ^ 47 * t ^ 8 + 14592 * k ^ 46 * t ^ 8 + 16896 * k ^ 45 * t ^ 8 + 320096 * k ^ 44 * t ^ 8 - 177952 * k ^ 43 * t ^ 8 + 4222320 * k ^ 42 * t ^ 8 - 9230720 * k ^ 41 * t ^ 8 - 128 * k ^ 41 * t ^ 7 + 47314705 * k ^ 40 * t ^ 8 - 320 * k ^ 40 * t ^ 7 - 140528665 * k ^ 39 * t ^ 8 - 6176 * k ^ 39 * t ^ 7 + 485720766 * k ^ 38 * t ^ 8 - 4240 * k ^ 38 * t ^ 7 - 1392029392 * k ^ 37 * t ^ 8 - 113528 * k ^ 37 * t ^ 7 + 4049194437 * k ^ 36 * t ^ 8 + 118596 * k ^ 36 * t ^ 7 - 10511973034 * k ^ 35 * t ^ 8 - 1299510 * k ^ 35 * t ^ 7 + 26390100251 * k ^ 34 * t ^ 8 + 3267277 * k ^ 34 * t ^ 7 + 448 * k ^ 34 * t ^ 6 - 61248747452 * k ^ 33 * t ^ 8 - 13182850 * k ^ 33 * t ^ 7 + 896 * k ^ 33 * t ^ 6 + 134612145630 * k ^ 32 * t ^ 8 + 37881016 * k ^ 32 * t ^ 7 + 17808 * k ^ 32 * t ^ 6 - 275087057945 * k ^ 31 * t ^ 8 - 115930270 * k ^ 31 * t ^ 7 + 3696 * k ^ 31 * t ^ 6 + 529279550340 * k ^ 30 * t ^ 8 + 300748165 * k ^ 30 * t ^ 7 + 266420 * k ^ 30 * t ^ 6 - 947499095685 * k ^ 29 * t ^ 8 - 774304440 * k ^ 29 * t ^ 7 - 405552 * k ^ 29 * t ^ 6 + 1585387078290 * k ^ 28 * t ^ 8 + 1785343010 * k ^ 28 * t ^ 7 + 2610671 * k ^ 28 * t ^ 6 - 2463965741140 * k ^ 27 * t ^ 8 - 3896124900 * k ^ 27 * t ^ 7 - 7027237 * k ^ 27 * t ^ 6 + 224 * k ^ 27 * t ^ 5 + 3568607629665 * k ^ 26 * t ^ 8 + 7795015230 * k ^ 26 * t ^ 7 + 23211321 * k ^ 26 * t ^ 6 + 336 * k ^ 26 * t ^ 5 - 4790956476130 * k ^ 25 * t ^ 8 - 14593219930 * k ^ 25 * t ^ 7 - 60599385 * k ^ 25 * t ^ 6 + 7056 * k ^ 25 * t ^ 5 + 5975131609695 * k ^ 24 * t ^ 8 + 24973398565 * k ^ 24 * t ^ 7 + 162101184 * k ^ 24 * t ^ 6 - 1960 * k ^ 24 * t ^ 5 - 6884140576168 * k ^ 23 * t ^ 8 - 39580177320 * k ^ 23 * t ^ 7 - 366175047 * k ^ 23 * t ^ 6 + 82390 * k ^ 23 * t ^ 5 + 7323338681266 * k ^ 22 * t ^ 8 + 57428766480 * k ^ 22 * t ^ 7 + 797028589 * k ^ 22 * t ^ 6 - 161399 * k ^ 22 * t ^ 5 - 7118986714021 * k ^ 21 * t ^ 8 - 76851657720 * k ^ 21 * t ^ 7 - 1551057487 * k ^ 21 * t ^ 6 + 677054 * k ^ 21 * t ^ 5 + 6285116926502 * k ^ 20 * t ^ 8 + 93860214985 * k ^ 20 * t ^ 7 + 2789962875 * k ^ 20 * t ^ 6 - 1780401 * k ^ 20 * t ^ 5 - 4909921829323 * k ^ 19 * t ^ 8 - 105282024400 * k ^ 19 * t ^ 7 - 4469197208 * k ^ 19 * t ^ 6 + 4913370 * k ^ 19 * t ^ 5 + 3281534112786 * k ^ 18 * t ^ 8 + 106832025940 * k ^ 18 * t ^ 7 + 6580399294 * k ^ 18 * t ^ 6 - 10772650 * k ^ 18 * t ^ 5 - 1656954280280 * k ^ 17 * t ^ 8 - 97963597520 * k ^ 17 * t ^ 7 - 8669591238 * k ^ 17 * t ^ 6 + 23832480 * k ^ 17 * t ^ 5 + 358502683855 * k ^ 16 * t ^ 8 + 78640453504 * k ^ 16 * t ^ 7 + 10408342854 * k ^ 16 * t ^ 6 - 44074100 * k ^ 16 * t ^ 5 + 501558414370 * k ^ 15 * t ^ 8 - 53874263210 * k ^ 15 * t ^ 7 - 11125649010 * k ^ 15 * t ^ 6 + 74254880 * k ^ 15 * t ^ 5 - 831797331695 * k ^ 14 * t ^ 8 + 27142096463 * k ^ 14 * t ^ 7 + 10736517456 * k ^ 14 * t ^ 6 - 107868250 * k ^ 14 * t ^ 5 + 781803625812 * k ^ 13 * t ^ 8 - 5289279410 * k ^ 13 * t ^ 7 - 8902835718 * k ^ 13 * t ^ 6 + 143307570 * k ^ 13 * t ^ 5 - 56 * k ^ 13 * t ^ 3 - 465828113134 * k ^ 12 * t ^ 8 - 9865288296 * k ^ 12 * t ^ 7 + 6305529006 * k ^ 12 * t ^ 6 - 163169174 * k ^ 12 * t ^ 5 - 28 * k ^ 12 * t ^ 3 + 118699903349 * k ^ 11 * t ^ 8 + 15530654642 * k ^ 11 * t ^ 7 - 3206366898 * k ^ 11 * t ^ 6 + 167879404 * k ^ 11 * t ^ 5 - 882 * k ^ 11 * t ^ 3 + 173796629732 * k ^ 10 * t ^ 8 - 14769934305 * k ^ 10 * t ^ 7 + 616892290 * k ^ 10 * t ^ 6 - 145395026 * k ^ 10 * t ^ 5 + 1099 * k ^ 10 * t ^ 3 - 294237500823 * k ^ 9 * t ^ 8 + 8650019464 * k ^ 9 * t ^ 7 + 1338077384 * k ^ 9 * t ^ 6 + 108419990 * k ^ 9 * t ^ 5 - 4886 * k ^ 9 * t ^ 3 + 289230966366 * k ^ 8 * t ^ 8 - 2260280390 * k ^ 8 * t ^ 7 - 2009551677 * k ^ 8 * t ^ 6 - 54920390 * k ^ 8 * t ^ 5 + 11130 * k ^ 8 * t ^ 3 - 174759370180 * k ^ 7 * t ^ 8 - 3344460468 * k ^ 7 * t ^ 7 + 1953846699 * k ^ 7 * t ^ 6 + 11873456 * k ^ 7 * t ^ 5 - 23016 * k ^ 7 * t ^ 3 + 45529921675 * k ^ 6 * t ^ 8 + 5592170910 * k ^ 6 * t ^ 7 - 1139964847 * k ^ 6 * t ^ 6 + 25005764 * k ^ 6 * t ^ 5 + 30156 * k ^ 6 * t ^ 3 + 28 * k ^ 6 * t ^ 2 + 66094630250 * k ^ 5 * t ^ 8 - 5558720550 * k ^ 5 * t ^ 7 + 309323595 * k ^ 5 * t ^ 6 - 37430176 * k ^ 5 * t ^ 5 - 41622 * k ^ 5 * t ^ 3 - 113735296875 * k ^ 4 * t ^ 8 + 3314189375 * k ^ 4 * t ^ 7 + 458332000 * k ^ 4 * t ^ 6 + 37346050 * k ^ 4 * t ^ 5 + 39508 * k ^ 4 * t ^ 3 + 231 * k ^ 4 * t ^ 2 + 110994150000 * k ^ 3 * t ^ 8 - 879862500 * k ^ 3 * t ^ 7 - 736981875 * k ^ 3 * t ^ 6 - 21021000 * k ^ 3 * t ^ 5 - 34216 * k ^ 3 * t ^ 3 - 385 * k ^ 3 * t ^ 2 - 68549031250 * k ^ 2 * t ^ 8 - 1252700000 * k ^ 2 * t ^ 7 + 746353125 * k ^ 2 * t ^ 6 + 6488125 * k ^ 2 * t ^ 5 + 17430 * k ^ 2 * t ^ 3 + 623 * k ^ 2 * t ^ 2 + 16731015625 * k * t ^ 8 + 2194062500 * k * t ^ 7 - 448459375 * k * t ^ 6 + 8793750 * k * t ^ 5 - 7000 * k * t ^ 3 - 595 * k * t ^ 2 + 24760390625 * t ^ 8 - 2111078125 * t ^ 7 + 112109375 * t ^ 6 - 14328125 * t ^ 5 - 9975 * t ^ 3 + 735 * t ^ 2) * hk + (t ^ 7 * (-4456000000 * k ^ 7 - 188000000 * k ^ 6 - 29588000000 * k ^ 5 + 59050000000 * k ^ 4 - 46920000000 * k ^ 3 - 8792000000 * k ^ 2 + 804000000 * k - 2476000000) + t ^ 6 * (-313800000 * k ^ 7 + 81100000 * k ^ 6 - 2115500000 * k ^ 5 + 4797000000 * k ^ 4 - 4797000000 * k ^ 3 + 941400000 * k ^ 2 - 350300000 * k - 36500000) + t ^ 5 * (-15000000 * k ^ 7 - 5050000 * k ^ 6 - 98150000 * k ^ 5 + 168900000 * k ^ 4 - 88400000 * k ^ 3 - 102000000 * k ^ 2 + 21250000 * k - 14850000) + t ^ 4 * (-100000 * k ^ 7 + 20000 * k ^ 6 - 680000 * k ^ 5 + 1490000 * k ^ 4 - 1490000 * k ^ 3 + 300000 * k ^ 2 - 150000 * k - 50000) + t ^ 3 * (-10000 * k ^ 7 + 2000 * k ^ 6 - 68000 * k ^ 5 + 149000 * k ^ 4 - 149000 * k ^ 3 + 30000 * k ^ 2 - 15000 * k - 5000) + t ^ 2 * (260 * k ^ 7 + 130 * k ^ 6 + 1530 * k ^ 5 - 2600 * k ^ 4 - 200 * k ^ 3 + 4820 * k ^ 2 - 2690 * k + 410) + t * (-2 * k ^ 7 - k ^ 6 - 15 * k ^ 5 + 20 * k ^ 4 - 20 * k ^ 3 + 6 * k ^ 2 - 17 * k - 15) - 1) * ht
set_option maxHeartbeats 0 in
lemma b12t2_zeta (k t z : B) (hk : P8 k = 0) (ht : 10 * t = 1)
    (hz : z = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7)) :
    z ^ 15 = 1 ∧ z ^ 2 + z ^ 4 + z ^ 5 + z ^ 7 = k ∧ k * (z + z ^ 5 + z ^ 8 + z ^ 13) = -1
      ∧ z ^ 4 + z ^ 8 + z ^ 10 + z ^ 14 = e_kp k t ∧ z + z ^ 2 + z ^ 10 + z ^ 11 = t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7) := by
  simp only [P8, e_kp] at hk ⊢
  have e1 : z ^ 1 = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7) := by rw [pow_one]; exact hz
  have e2 : z ^ 2 = t ^ 3 * (-825 - 850 * k + 775 * k ^ 2 - 350 * k ^ 3 - 450 * k ^ 4 - 375 * k ^ 5 - 100 * k ^ 6 - 25 * k ^ 7) := by
    linear_combination z * e1 + (t ^ 3 * (375 * k ^ 7 + 450 * k ^ 6 + 2675 * k ^ 5 - 2050 * k ^ 4 - 650 * k ^ 3 + 3175 * k ^ 2 + 2300 * k - 75)) * e1 + (140625 * k ^ 6 * t ^ 6 + 196875 * k ^ 5 * t ^ 6 + 1027500 * k ^ 4 * t ^ 6 - 551250 * k ^ 3 * t ^ 6 - 440000 * k ^ 2 * t ^ 6 + 1335625 * k * t ^ 6 + 830625 * t ^ 6) * hk + (t ^ 5 * (-2500 * k ^ 7 - 10000 * k ^ 6 - 37500 * k ^ 5 - 45000 * k ^ 4 - 35000 * k ^ 3 + 77500 * k ^ 2 - 85000 * k - 82500) + t ^ 4 * (-250 * k ^ 7 - 1000 * k ^ 6 - 3750 * k ^ 5 - 4500 * k ^ 4 - 3500 * k ^ 3 + 7750 * k ^ 2 - 8500 * k - 8250) + t ^ 3 * (-25 * k ^ 7 - 100 * k ^ 6 - 375 * k ^ 5 - 450 * k ^ 4 - 350 * k ^ 3 + 775 * k ^ 2 - 850 * k - 825)) * ht
  have e3 : z ^ 3 = t ^ 3 * (325 - 2350 * k - 2375 * k ^ 2 - 250 * k ^ 3 + 3250 * k ^ 4 - 2525 * k ^ 5 - 300 * k ^ 6 - 375 * k ^ 7) := by
    linear_combination z * e2 + (t ^ 3 * (-25 * k ^ 7 - 100 * k ^ 6 - 375 * k ^ 5 - 450 * k ^ 4 - 350 * k ^ 3 + 775 * k ^ 2 - 850 * k - 825)) * e1 + (-9375 * k ^ 6 * t ^ 6 - 39375 * k ^ 5 * t ^ 6 - 147500 * k ^ 4 * t ^ 6 - 196250 * k ^ 3 * t ^ 6 - 162500 * k ^ 2 * t ^ 6 + 253125 * k * t ^ 6 - 263125 * t ^ 6) * hk + (t ^ 5 * (-37500 * k ^ 7 - 30000 * k ^ 6 - 252500 * k ^ 5 + 325000 * k ^ 4 - 25000 * k ^ 3 - 237500 * k ^ 2 - 235000 * k + 32500) + t ^ 4 * (-3750 * k ^ 7 - 3000 * k ^ 6 - 25250 * k ^ 5 + 32500 * k ^ 4 - 2500 * k ^ 3 - 23750 * k ^ 2 - 23500 * k + 3250) + t ^ 3 * (-375 * k ^ 7 - 300 * k ^ 6 - 2525 * k ^ 5 + 3250 * k ^ 4 - 250 * k ^ 3 - 2375 * k ^ 2 - 2350 * k + 325)) * ht
  have e4 : z ^ 4 = t ^ 3 * (675 + 1350 * k - 625 * k ^ 2 - 1150 * k ^ 3 + 950 * k ^ 4 - 75 * k ^ 5 + 100 * k ^ 6 - 25 * k ^ 7) := by
    linear_combination z * e3 + (t ^ 3 * (-375 * k ^ 7 - 300 * k ^ 6 - 2525 * k ^ 5 + 3250 * k ^ 4 - 250 * k ^ 3 - 2375 * k ^ 2 - 2350 * k + 325)) * e1 + (-140625 * k ^ 6 * t ^ 6 - 140625 * k ^ 5 * t ^ 6 - 960000 * k ^ 4 * t ^ 6 + 1008750 * k ^ 3 * t ^ 6 + 200000 * k ^ 2 * t ^ 6 - 1125625 * k * t ^ 6 - 699375 * t ^ 6) * hk + (t ^ 5 * (-2500 * k ^ 7 + 10000 * k ^ 6 - 7500 * k ^ 5 + 95000 * k ^ 4 - 115000 * k ^ 3 - 62500 * k ^ 2 + 135000 * k + 67500) + t ^ 4 * (-250 * k ^ 7 + 1000 * k ^ 6 - 750 * k ^ 5 + 9500 * k ^ 4 - 11500 * k ^ 3 - 6250 * k ^ 2 + 13500 * k + 6750) + t ^ 3 * (-25 * k ^ 7 + 100 * k ^ 6 - 75 * k ^ 5 + 950 * k ^ 4 - 1150 * k ^ 3 - 625 * k ^ 2 + 1350 * k + 675)) * ht
  have e5 : z ^ 5 = t ^ 2 * (-60 + 235 * k + 145 * k ^ 2 + 40 * k ^ 3 - 170 * k ^ 4 + 180 * k ^ 5 + 25 * k ^ 6 + 25 * k ^ 7) := by
    linear_combination z * e4 + (t ^ 3 * (-25 * k ^ 7 + 100 * k ^ 6 - 75 * k ^ 5 + 950 * k ^ 4 - 1150 * k ^ 3 - 625 * k ^ 2 + 1350 * k + 675)) * e1 + (-9375 * k ^ 6 * t ^ 6 + 35625 * k ^ 5 * t ^ 6 - 20000 * k ^ 4 * t ^ 6 + 346250 * k ^ 3 * t ^ 6 - 350000 * k ^ 2 * t ^ 6 - 349375 * k * t ^ 6 + 549375 * t ^ 6) * hk + (t ^ 5 * (25000 * k ^ 7 + 25000 * k ^ 6 + 180000 * k ^ 5 - 170000 * k ^ 4 + 40000 * k ^ 3 + 145000 * k ^ 2 + 235000 * k - 60000) + t ^ 4 * (2500 * k ^ 7 + 2500 * k ^ 6 + 18000 * k ^ 5 - 17000 * k ^ 4 + 4000 * k ^ 3 + 14500 * k ^ 2 + 23500 * k - 6000) + t ^ 3 * (250 * k ^ 7 + 250 * k ^ 6 + 1800 * k ^ 5 - 1700 * k ^ 4 + 400 * k ^ 3 + 1450 * k ^ 2 + 2350 * k - 600) + t ^ 2 * (25 * k ^ 7 + 25 * k ^ 6 + 180 * k ^ 5 - 170 * k ^ 4 + 40 * k ^ 3 + 145 * k ^ 2 + 235 * k - 60)) * ht
  have e6 : z ^ 6 = t ^ 3 * (-725 - 1500 * k - 1275 * k ^ 2 + 1250 * k ^ 3 - 750 * k ^ 4 - 675 * k ^ 5 - 250 * k ^ 6 - 75 * k ^ 7) := by
    linear_combination z * e5 + (t ^ 2 * (25 * k ^ 7 + 25 * k ^ 6 + 180 * k ^ 5 - 170 * k ^ 4 + 40 * k ^ 3 + 145 * k ^ 2 + 235 * k - 60)) * e1 + (9375 * k ^ 6 * t ^ 5 + 11250 * k ^ 5 * t ^ 5 + 68750 * k ^ 4 * t ^ 5 - 49000 * k ^ 3 * t ^ 5 - 1000 * k ^ 2 * t ^ 5 + 71375 * k * t ^ 5 + 77000 * t ^ 5) * hk + (t ^ 4 * (-750 * k ^ 7 - 2500 * k ^ 6 - 6750 * k ^ 5 - 7500 * k ^ 4 + 12500 * k ^ 3 - 12750 * k ^ 2 - 15000 * k - 7250) + t ^ 3 * (-75 * k ^ 7 - 250 * k ^ 6 - 675 * k ^ 5 - 750 * k ^ 4 + 1250 * k ^ 3 - 1275 * k ^ 2 - 1500 * k - 725)) * ht
  have e7 : z ^ 7 = t ^ 2 * (75 - 185 * k - 160 * k ^ 2 + 110 * k ^ 3 + 120 * k ^ 4 - 135 * k ^ 5 - 25 * k ^ 6 - 20 * k ^ 7) := by
    linear_combination z * e6 + (t ^ 3 * (-75 * k ^ 7 - 250 * k ^ 6 - 675 * k ^ 5 - 750 * k ^ 4 + 1250 * k ^ 3 - 1275 * k ^ 2 - 1500 * k - 725)) * e1 + (-28125 * k ^ 6 * t ^ 6 - 99375 * k ^ 5 * t ^ 6 - 270000 * k ^ 4 * t ^ 6 - 331250 * k ^ 3 * t ^ 6 + 412500 * k ^ 2 * t ^ 6 - 400625 * k * t ^ 6 - 695625 * t ^ 6) * hk + (t ^ 5 * (-20000 * k ^ 7 - 25000 * k ^ 6 - 135000 * k ^ 5 + 120000 * k ^ 4 + 110000 * k ^ 3 - 160000 * k ^ 2 - 185000 * k + 75000) + t ^ 4 * (-2000 * k ^ 7 - 2500 * k ^ 6 - 13500 * k ^ 5 + 12000 * k ^ 4 + 11000 * k ^ 3 - 16000 * k ^ 2 - 18500 * k + 7500) + t ^ 3 * (-200 * k ^ 7 - 250 * k ^ 6 - 1350 * k ^ 5 + 1200 * k ^ 4 + 1100 * k ^ 3 - 1600 * k ^ 2 - 1850 * k + 750) + t ^ 2 * (-20 * k ^ 7 - 25 * k ^ 6 - 135 * k ^ 5 + 120 * k ^ 4 + 110 * k ^ 3 - 160 * k ^ 2 - 185 * k + 75)) * ht
  have e8 : z ^ 8 = t ^ 3 * (625 + 1800 * k + 1875 * k ^ 2 - 850 * k ^ 3 - 1450 * k ^ 4 + 1975 * k ^ 5 + 350 * k ^ 6 + 275 * k ^ 7) := by
    linear_combination z * e7 + (t ^ 2 * (-20 * k ^ 7 - 25 * k ^ 6 - 135 * k ^ 5 + 120 * k ^ 4 + 110 * k ^ 3 - 160 * k ^ 2 - 185 * k + 75)) * e1 + (-7500 * k ^ 6 * t ^ 5 - 10875 * k ^ 5 * t ^ 5 - 52000 * k ^ 4 * t ^ 5 + 34000 * k ^ 3 * t ^ 5 + 52250 * k ^ 2 * t ^ 5 - 61750 * k * t ^ 5 - 68125 * t ^ 5) * hk + (t ^ 4 * (2750 * k ^ 7 + 3500 * k ^ 6 + 19750 * k ^ 5 - 14500 * k ^ 4 - 8500 * k ^ 3 + 18750 * k ^ 2 + 18000 * k + 6250) + t ^ 3 * (275 * k ^ 7 + 350 * k ^ 6 + 1975 * k ^ 5 - 1450 * k ^ 4 - 850 * k ^ 3 + 1875 * k ^ 2 + 1800 * k + 625)) * ht
  have e9 : z ^ 9 = t ^ 3 * (-675 + 1150 * k + 2825 * k ^ 2 - 250 * k ^ 3 - 1750 * k ^ 4 + 1475 * k ^ 5 + 200 * k ^ 6 + 225 * k ^ 7) := by
    linear_combination z * e8 + (t ^ 3 * (275 * k ^ 7 + 350 * k ^ 6 + 1975 * k ^ 5 - 1450 * k ^ 4 - 850 * k ^ 3 + 1875 * k ^ 2 + 1800 * k + 625)) * e1 + (103125 * k ^ 6 * t ^ 6 + 151875 * k ^ 5 * t ^ 6 + 760000 * k ^ 4 * t ^ 6 - 383750 * k ^ 3 * t ^ 6 - 457500 * k ^ 2 * t ^ 6 + 780625 * k * t ^ 6 + 628125 * t ^ 6) * hk + (t ^ 5 * (22500 * k ^ 7 + 20000 * k ^ 6 + 147500 * k ^ 5 - 175000 * k ^ 4 - 25000 * k ^ 3 + 282500 * k ^ 2 + 115000 * k - 67500) + t ^ 4 * (2250 * k ^ 7 + 2000 * k ^ 6 + 14750 * k ^ 5 - 17500 * k ^ 4 - 2500 * k ^ 3 + 28250 * k ^ 2 + 11500 * k - 6750) + t ^ 3 * (225 * k ^ 7 + 200 * k ^ 6 + 1475 * k ^ 5 - 1750 * k ^ 4 - 250 * k ^ 3 + 2825 * k ^ 2 + 1150 * k - 675)) * ht
  have e10 : z ^ 10 = t ^ 2 * (-40 - 235 * k - 145 * k ^ 2 - 40 * k ^ 3 + 170 * k ^ 4 - 180 * k ^ 5 - 25 * k ^ 6 - 25 * k ^ 7) := by
    linear_combination z * e9 + (t ^ 3 * (225 * k ^ 7 + 200 * k ^ 6 + 1475 * k ^ 5 - 1750 * k ^ 4 - 250 * k ^ 3 + 2825 * k ^ 2 + 1150 * k - 675)) * e1 + (84375 * k ^ 6 * t ^ 6 + 91875 * k ^ 5 * t ^ 6 + 562500 * k ^ 4 * t ^ 6 - 533750 * k ^ 3 * t ^ 6 - 252500 * k ^ 2 * t ^ 6 + 1161875 * k * t ^ 6 + 450625 * t ^ 6) * hk + (t ^ 5 * (-25000 * k ^ 7 - 25000 * k ^ 6 - 180000 * k ^ 5 + 170000 * k ^ 4 - 40000 * k ^ 3 - 145000 * k ^ 2 - 235000 * k - 40000) + t ^ 4 * (-2500 * k ^ 7 - 2500 * k ^ 6 - 18000 * k ^ 5 + 17000 * k ^ 4 - 4000 * k ^ 3 - 14500 * k ^ 2 - 23500 * k - 4000) + t ^ 3 * (-250 * k ^ 7 - 250 * k ^ 6 - 1800 * k ^ 5 + 1700 * k ^ 4 - 400 * k ^ 3 - 1450 * k ^ 2 - 2350 * k - 400) + t ^ 2 * (-25 * k ^ 7 - 25 * k ^ 6 - 180 * k ^ 5 + 170 * k ^ 4 - 40 * k ^ 3 - 145 * k ^ 2 - 235 * k - 40)) * ht
  have e11 : z ^ 11 = t ^ 1 * (8 - 8 * k - 19 * k ^ 2 - 6 * k ^ 3 + 28 * k ^ 4 - 20 * k ^ 5 - 2 * k ^ 6 - 3 * k ^ 7) := by
    linear_combination z * e10 + (t ^ 2 * (-25 * k ^ 7 - 25 * k ^ 6 - 180 * k ^ 5 + 170 * k ^ 4 - 40 * k ^ 3 - 145 * k ^ 2 - 235 * k - 40)) * e1 + (-9375 * k ^ 6 * t ^ 5 - 11250 * k ^ 5 * t ^ 5 - 68750 * k ^ 4 * t ^ 5 + 49000 * k ^ 3 * t ^ 5 + 1000 * k ^ 2 * t ^ 5 - 71375 * k * t ^ 5 - 77000 * t ^ 5) * hk + (t ^ 4 * (-3000 * k ^ 7 - 2000 * k ^ 6 - 20000 * k ^ 5 + 28000 * k ^ 4 - 6000 * k ^ 3 - 19000 * k ^ 2 - 8000 * k + 8000) + t ^ 3 * (-300 * k ^ 7 - 200 * k ^ 6 - 2000 * k ^ 5 + 2800 * k ^ 4 - 600 * k ^ 3 - 1900 * k ^ 2 - 800 * k + 800) + t ^ 2 * (-30 * k ^ 7 - 20 * k ^ 6 - 200 * k ^ 5 + 280 * k ^ 4 - 60 * k ^ 3 - 190 * k ^ 2 - 80 * k + 80) + t * (-3 * k ^ 7 - 2 * k ^ 6 - 20 * k ^ 5 + 28 * k ^ 4 - 6 * k ^ 3 - 19 * k ^ 2 - 8 * k + 8)) * ht
  have e12 : z ^ 12 = t ^ 3 * (75 + 2700 * k + 825 * k ^ 2 - 750 * k ^ 3 - 750 * k ^ 4 + 1725 * k ^ 5 + 350 * k ^ 6 + 225 * k ^ 7) := by
    linear_combination z * e11 + (t * (-3 * k ^ 7 - 2 * k ^ 6 - 20 * k ^ 5 + 28 * k ^ 4 - 6 * k ^ 3 - 19 * k ^ 2 - 8 * k + 8)) * e1 + (-1125 * k ^ 6 * t ^ 4 - 975 * k ^ 5 * t ^ 4 - 7575 * k ^ 4 * t ^ 4 + 8825 * k ^ 3 * t ^ 4 + 275 * k ^ 2 * t ^ 4 - 9350 * k * t ^ 4 - 1350 * t ^ 4) * hk + (t ^ 3 * (225 * k ^ 7 + 350 * k ^ 6 + 1725 * k ^ 5 - 750 * k ^ 4 - 750 * k ^ 3 + 825 * k ^ 2 + 2700 * k + 75)) * ht
  have e13 : z ^ 13 = t ^ 2 * (-95 + 55 * k + 50 * k ^ 2 + 110 * k ^ 3 - 180 * k ^ 4 + 55 * k ^ 5 - 5 * k ^ 6 + 10 * k ^ 7) := by
    linear_combination z * e12 + (t ^ 3 * (225 * k ^ 7 + 350 * k ^ 6 + 1725 * k ^ 5 - 750 * k ^ 4 - 750 * k ^ 3 + 825 * k ^ 2 + 2700 * k + 75)) * e1 + (84375 * k ^ 6 * t ^ 6 + 148125 * k ^ 5 * t ^ 6 + 667500 * k ^ 4 * t ^ 6 - 143750 * k ^ 3 * t ^ 6 - 360000 * k ^ 2 * t ^ 6 + 364375 * k * t ^ 6 + 944375 * t ^ 6) * hk + (t ^ 5 * (10000 * k ^ 7 - 5000 * k ^ 6 + 55000 * k ^ 5 - 180000 * k ^ 4 + 110000 * k ^ 3 + 50000 * k ^ 2 + 55000 * k - 95000) + t ^ 4 * (1000 * k ^ 7 - 500 * k ^ 6 + 5500 * k ^ 5 - 18000 * k ^ 4 + 11000 * k ^ 3 + 5000 * k ^ 2 + 5500 * k - 9500) + t ^ 3 * (100 * k ^ 7 - 50 * k ^ 6 + 550 * k ^ 5 - 1800 * k ^ 4 + 1100 * k ^ 3 + 500 * k ^ 2 + 550 * k - 950) + t ^ 2 * (10 * k ^ 7 - 5 * k ^ 6 + 55 * k ^ 5 - 180 * k ^ 4 + 110 * k ^ 3 + 50 * k ^ 2 + 55 * k - 95)) * ht
  have e14 : z ^ 14 = t ^ 1 * (-25 * k - 22 * k ^ 2 + 14 * k ^ 3 + 8 * k ^ 4 - 14 * k ^ 5 - 3 * k ^ 6 - 2 * k ^ 7) := by
    linear_combination z * e13 + (t ^ 2 * (10 * k ^ 7 - 5 * k ^ 6 + 55 * k ^ 5 - 180 * k ^ 4 + 110 * k ^ 3 + 50 * k ^ 2 + 55 * k - 95)) * e1 + (3750 * k ^ 6 * t ^ 5 - 1125 * k ^ 5 * t ^ 5 + 20000 * k ^ 4 * t ^ 5 - 62500 * k ^ 3 * t ^ 5 + 25750 * k ^ 2 * t ^ 5 + 34500 * k * t ^ 5 + 7125 * t ^ 5) * hk + (t ^ 4 * (-2000 * k ^ 7 - 3000 * k ^ 6 - 14000 * k ^ 5 + 8000 * k ^ 4 + 14000 * k ^ 3 - 22000 * k ^ 2 - 25000 * k) + t ^ 3 * (-200 * k ^ 7 - 300 * k ^ 6 - 1400 * k ^ 5 + 800 * k ^ 4 + 1400 * k ^ 3 - 2200 * k ^ 2 - 2500 * k) + t ^ 2 * (-20 * k ^ 7 - 30 * k ^ 6 - 140 * k ^ 5 + 80 * k ^ 4 + 140 * k ^ 3 - 220 * k ^ 2 - 250 * k) + t * (-2 * k ^ 7 - 3 * k ^ 6 - 14 * k ^ 5 + 8 * k ^ 4 + 14 * k ^ 3 - 22 * k ^ 2 - 25 * k)) * ht
  have e15 : z ^ 15 = (1) := by
    linear_combination z * e14 + (t * (-2 * k ^ 7 - 3 * k ^ 6 - 14 * k ^ 5 + 8 * k ^ 4 + 14 * k ^ 3 - 22 * k ^ 2 - 25 * k)) * e1 + (-750 * k ^ 6 * t ^ 4 - 1275 * k ^ 5 * t ^ 4 - 5425 * k ^ 4 * t ^ 4 + 1875 * k ^ 3 * t ^ 4 + 6025 * k ^ 2 * t ^ 4 - 8125 * k * t ^ 4 - 10000 * t ^ 4) * hk + (1000 * t ^ 3 + 100 * t ^ 2 + 10 * t + 1) * ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (by linear_combination e15 + (0) * hk + (0) * ht)
  · exact (by linear_combination e2 + e4 + e5 + e7 + (0) * hk + (10 * k * t + k + t ^ 2 * (-5 * k ^ 7 - 45 * k ^ 5 + 50 * k ^ 4 - 150 * k ^ 3 + 15 * k ^ 2 + 50 * k - 15)) * ht)
  · exact (by linear_combination k * e1 + k * e5 + k * e8 + k * e13 + (650 * t ^ 3 + 35 * t ^ 2) * hk + (t ^ 2 * (15 * k ^ 7 + 10 * k ^ 6 + 105 * k ^ 5 - 150 * k ^ 4 + 50 * k ^ 3 - 45 * k ^ 2 + 120 * k - 65) - 10 * t - 1) * ht)
  · exact (by linear_combination e4 + e8 + e10 + e14 + (0) * hk + (t ^ 2 * (25 * k ^ 7 + 45 * k ^ 6 + 190 * k ^ 5 - 50 * k ^ 4 - 200 * k ^ 3 + 125 * k ^ 2 + 315 * k + 130) + t * (2 * k ^ 6 + k ^ 5 + 12 * k ^ 4 - 24 * k ^ 3 - 2 * k ^ 2 + 8 * k + 9)) * ht)
  · exact (by linear_combination e1 + e2 + e10 + e11 + (0) * hk + (t ^ 2 * (35 * k ^ 7 + 35 * k ^ 6 + 230 * k ^ 5 - 250 * k ^ 4 - 100 * k ^ 3 + 395 * k ^ 2 + 145 * k - 90) + t * (k ^ 7 + k ^ 6 + 5 * k ^ 5 - 8 * k ^ 4 - 14 * k ^ 3 + 25 * k ^ 2 - 9 * k - 13)) * ht)
end CM3
end OMA.H4
end
section
namespace OMA.H4
open OMA.S_oeis_a329478
def Fq (n k : ℕ) : ℚ := ((n.choose k : ℕ) : ℚ) ^ 2 * ((n + k).choose k : ℕ)
def Qq (n k : ℕ) : ℚ := (k : ℚ) ^ 2 + 6 * k * n + 7 * k - 11 * (n : ℚ) ^ 2 - 37 * n - 30
def Gq (n k : ℕ) : ℚ :=
  (k : ℚ) * Qq n k * (((n + 1).choose (k - 1) : ℕ) : ℚ) ^ 2 * ((n + k).choose k : ℕ) / ((n : ℚ) + 1)
lemma key_alg (N J u w c0 c1 c2 w1 w2 w1' : ℚ) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (h2 : (N + 2) * u = c2 * (J + 1)) (h1 : c1 * (J + 1) = u * (N + 1 - J))
    (h0 : c0 * (N + 1) = c1 * (N - J)) (hw1 : w * (N + J + 2) = w1 * (N + 1))
    (hw2 : w1 * (N + J + 3) = w2 * (N + 2)) (hw1' : (N + J + 2) * w = w1' * (J + 2)) :
    (N + 2) ^ 2 * (c2 ^ 2 * w2) - (11 * N ^ 2 + 33 * N + 25) * (c1 ^ 2 * w1)
        - (N + 1) ^ 2 * (c0 ^ 2 * w)
      = (J + 2) * ((J + 2) ^ 2 + 6 * (J + 2) * N + 7 * (J + 2) - 11 * N ^ 2 - 37 * N - 30)
            * c1 ^ 2 * w1' / (N + 1)
        - (J + 1) * ((J + 1) ^ 2 + 6 * (J + 1) * N + 7 * (J + 1) - 11 * N ^ 2 - 37 * N - 30)
            * u ^ 2 * w / (N + 1) := by
  have hJ1 : J + 1 ≠ 0 := by intro h; linarith
  have hJ2 : J + 2 ≠ 0 := by intro h; linarith
  have hN1 : N + 1 ≠ 0 := by intro h; linarith
  have hN2 : N + 2 ≠ 0 := by intro h; linarith
  have e2 : c2 = (N + 2) * u / (J + 1) := by rw [eq_div_iff hJ1]; exact h2.symm
  have e1 : c1 = u * (N + 1 - J) / (J + 1) := by rw [eq_div_iff hJ1]; exact h1
  have e0 : c0 = c1 * (N - J) / (N + 1) := by rw [eq_div_iff hN1]; exact h0
  have ew1 : w1 = w * (N + J + 2) / (N + 1) := by rw [eq_div_iff hN1]; exact hw1.symm
  have ew2 : w2 = w1 * (N + J + 3) / (N + 2) := by rw [eq_div_iff hN2]; exact hw2.symm
  have ew1' : w1' = (N + J + 2) * w / (J + 2) := by rw [eq_div_iff hJ2]; exact hw1'.symm
  subst e0 ew2
  subst e1 e2 ew1 ew1'
  field_simp
  ring
lemma local_id (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * Fq (n + 2) k - (11 * (n : ℚ) ^ 2 + 33 * n + 25) * Fq (n + 1) k
        - ((n : ℚ) + 1) ^ 2 * Fq n k
      = Gq n (k + 1) - Gq n k := by
  rcases k with _ | j
  · have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
    simp [Fq, Gq, Qq]
    field_simp
    ring
  · have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have r2 : ((n : ℚ) + 2) * (((n + 1).choose j : ℕ) : ℚ)
        = (((n + 2).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) := by
      have h : (n + 2) * (n + 1).choose j = (n + 2).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq (n + 1) j
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have r1 : (((n + 1).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1)
        = (((n + 1).choose j : ℕ) : ℚ) * ((n : ℚ) + 1 - j) := by
      by_cases hjn : j ≤ n + 1
      · have h := Nat.choose_succ_right_eq (n + 1) j
        have h' := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast [Nat.cast_sub hjn] at h'
        linear_combination h'
      · rw [Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < j by omega)]
        simp
    have r0 : (((n).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 1)
        = (((n + 1).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) - j) := by
      by_cases hjn : j ≤ n
      · have h := Nat.choose_mul_succ_eq n (j + 1)
        rw [show n + 1 - (j + 1) = n - j by omega] at h
        have h' := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast [Nat.cast_sub hjn] at h'
        linear_combination h'
      · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega)]
        simp
    have rw1 : (((n + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + j + 2)
        = (((n + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 1) := by
      have h := Nat.choose_mul_succ_eq (n + (j + 1)) (j + 1)
      rw [show n + (j + 1) + 1 - (j + 1) = n + 1 by omega,
        show n + (j + 1) + 1 = n + 1 + (j + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have rw2 : (((n + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + j + 3)
        = (((n + 2 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
      have h := Nat.choose_mul_succ_eq (n + 1 + (j + 1)) (j + 1)
      rw [show n + 1 + (j + 1) + 1 - (j + 1) = n + 2 by omega,
        show n + 1 + (j + 1) + 1 = n + 2 + (j + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have rw1' : ((n : ℚ) + j + 2) * (((n + (j + 1)).choose (j + 1) : ℕ) : ℚ)
        = (((n + (j + 1 + 1)).choose (j + 1 + 1) : ℕ) : ℚ) * ((j : ℚ) + 2) := by
      have h := Nat.add_one_mul_choose_eq (n + (j + 1)) (j + 1)
      rw [show n + (j + 1) + 1 = n + (j + 1 + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have K := key_alg (n : ℚ) (j : ℚ) _ _ _ _ _ _ _ _ hn hj r2 r1 r0 rw1 rw2 rw1'
    simp only [Fq, Gq, Qq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination K
lemma beta_q (m M : ℕ) (h : m ≤ M) :
    ((beta m : ℤ) : ℚ) = ∑ k ∈ Finset.range (M + 1), Fq m k := by
  have e : ((beta m : ℤ) : ℚ) = ∑ k ∈ Finset.range (m + 1), Fq m k := by
    simp only [beta, Fq, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  rw [e]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    simp [Fq, Nat.choose_eq_zero_of_lt (show m < k by omega)]
theorem beta_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * beta (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * beta (n + 1) + ((n : ℤ) + 1) ^ 2 * beta n := by
  have key : ((n : ℚ) + 2) ^ 2 * ((beta (n + 2) : ℤ) : ℚ)
      = (11 * (n : ℚ) ^ 2 + 33 * n + 25) * ((beta (n + 1) : ℤ) : ℚ)
        + ((n : ℚ) + 1) ^ 2 * ((beta n : ℤ) : ℚ) := by
    rw [beta_q (n + 2) (n + 2) le_rfl, beta_q (n + 1) (n + 2) (by omega),
      beta_q n (n + 2) (by omega)]
    have hs : ∑ k ∈ Finset.range (n + 2 + 1), (((n : ℚ) + 2) ^ 2 * Fq (n + 2) k
        - (11 * (n : ℚ) ^ 2 + 33 * n + 25) * Fq (n + 1) k - ((n : ℚ) + 1) ^ 2 * Fq n k)
        = Gq n (n + 2 + 1) - Gq n 0 := by
      rw [← Finset.sum_range_sub (Gq n) (n + 2 + 1)]
      exact Finset.sum_congr rfl (fun k _ => local_id n k)
    have hG0 : Gq n 0 = 0 := by unfold Gq; simp
    have hc : (n + 1).choose (n + 2 + 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hG3 : Gq n (n + 2 + 1) = 0 := by unfold Gq; rw [hc]; simp
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hG0, hG3] at hs
    linear_combination hs
  exact_mod_cast key
theorem beta_zero : beta 0 = 1 := by
  simp [beta]
theorem beta_one : beta 1 = 3 := by
  simp [beta, Finset.sum_range_succ]
lemma beta_zmod (p m : ℕ) : ((beta m : ℤ) : ZMod p)
    = ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ZMod p) ^ 2 * ((m + j).choose j : ℕ) := by
  simp only [beta, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
lemma luc (p a b : ℕ) [Fact p.Prime] :
    (((p * a).choose (p * b) : ℕ) : ZMod p) = ((a.choose b : ℕ) : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_mul_mul_modEq_choose_nat
theorem beta_pred_prime (p : ℕ) (hp : p.Prime) : ((beta (p - 1) : ℤ) : ZMod p) = 1 := by
  rw [beta_zmod]
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range (p - 1 + 1) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  rw [← Finset.sum_subset hsub ?_]
  · simp
  · intro j hj hj0
    simp only [Finset.mem_range, Finset.mem_singleton] at hj hj0
    have hp2 := hp.two_le
    have hd : p ∣ (p - 1 + j).choose j := hp.dvd_choose (by omega) (by omega) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring
theorem beta_prime (p : ℕ) (hp : p.Prime) : ((beta p : ℤ) : ZMod p) = 3 := by
  haveI := Fact.mk hp
  rw [beta_zmod]
  have hp0 := hp.ne_zero
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub ?_]
  · have h21 : (((p + p).choose p : ℕ) : ZMod p) = 2 := by
      have h := luc p 2 1
      rw [mul_one, mul_two] at h
      rw [h]
      simp
    have hn1 : (0 : ℕ) ∉ ({p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hn1, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.choose_self, add_zero, Nat.cast_one, one_pow, mul_one,
      one_mul, h21]
    norm_num
  · intro j hj hjs
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hj hjs
    have hd : p ∣ p.choose j := hp.dvd_choose_self hjs.1 (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring
theorem beta_two_prime (p : ℕ) (hp : p.Prime) : ((beta (2 * p) : ℤ) : ZMod p) = 19 := by
  haveI := Fact.mk hp
  rw [beta_zmod]
  have hp0 := hp.ne_zero
  have hsub : ({0, p, 2 * p} : Finset ℕ) ⊆ Finset.range (2 * p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub ?_]
  · have h21 : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
      have h := luc p 2 1
      rw [mul_one, mul_comm p 2] at h
      rw [h]
      simp
    have h31 : (((2 * p + p).choose p : ℕ) : ZMod p) = 3 := by
      have h := luc p 3 1
      rw [mul_one, show p * 3 = 2 * p + p by ring] at h
      rw [h]
      simp
    have h42 : (((2 * p + 2 * p).choose (2 * p) : ℕ) : ZMod p) = 6 := by
      have h := luc p 4 2
      rw [show p * 4 = 2 * p + 2 * p by ring, show p * 2 = 2 * p by ring] at h
      rw [h, show Nat.choose 4 2 = 6 from rfl]
      simp
    have hn1 : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    have hn2 : p ∉ ({2 * p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    rw [h21, h31, h42]
    simp only [Nat.choose_zero_right, Nat.choose_self, add_zero, Nat.cast_one, one_pow, mul_one,
      one_mul]
    norm_num
  · intro x hx hxs
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hxs
    have hmod : x % p ≠ 0 := by
      intro h0
      have h1 := Nat.mod_add_div x p
      rw [h0, zero_add] at h1
      have h2 : x / p < 3 := Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨hx0, hxp, hx2⟩ := hxs
      generalize x / p = q at h1 h2
      interval_cases q <;> omega
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * p) (k := x) (p := p)
    rw [show 2 * p % p = 0 by simp, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hmod),
      zero_mul] at hL
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hL]
    simp
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
noncomputable def P8poly (p : ℕ) : (ZMod (p ^ 2))[X] :=
  X ^ 8 + X ^ 7 + 7 * X ^ 6 - 7 * X ^ 5 + 7 * X ^ 3 + 7 * X ^ 2 - X + 1
lemma one_lt_sq_of (p : ℕ) (hp5 : 5 < p) : 1 < p ^ 2 := by
  have h1 : 1 < p := by omega
  nlinarith
lemma P8_monic (p : ℕ) (hp5 : 5 < p) : (P8poly p).Monic := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  unfold P8poly
  monicity!
lemma P8_natDegree (p : ℕ) (hp5 : 5 < p) : (P8poly p).natDegree = 8 := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  unfold P8poly
  compute_degree!
lemma eq_zero_of_dvd (p : ℕ) (hp5 : 5 < p) (q : (ZMod (p ^ 2))[X]) (hq : q.degree < 8)
    (h : P8poly p ∣ q) : q = 0 := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  have hm := P8_monic p hp5
  have hdeg : q.degree < (P8poly p).degree := by
    rw [degree_eq_natDegree hm.ne_zero, P8_natDegree p hp5]
    exact_mod_cast hq
  have h1 : q %ₘ P8poly p = q := (modByMonic_eq_self_iff hm).2 hdeg
  calc q = q %ₘ P8poly p := h1.symm
    _ = 0 := (modByMonic_eq_zero_iff_dvd hm).2 h
lemma root_eq (p : ℕ) :
    AdjoinRoot.root (P8poly p) ^ 8 + AdjoinRoot.root (P8poly p) ^ 7
      + 7 * AdjoinRoot.root (P8poly p) ^ 6 - 7 * AdjoinRoot.root (P8poly p) ^ 5
      + 7 * AdjoinRoot.root (P8poly p) ^ 3 + 7 * AdjoinRoot.root (P8poly p) ^ 2
      - AdjoinRoot.root (P8poly p) + 1 = 0 := by
  have h : AdjoinRoot.mk (P8poly p)
      (X ^ 8 + X ^ 7 + 7 * X ^ 6 - 7 * X ^ 5 + 7 * X ^ 3 + 7 * X ^ 2 - X + 1) = 0 :=
    AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, AdjoinRoot.mk_X] at h
  exact h
lemma ten_inv (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ t : AdjoinRoot (P8poly p), 10 * t = 1 := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp (by norm_num)).2 (by omega)
  have h10 : Nat.Coprime p 10 := Nat.Coprime.mul_right h2 h5
  have hc : Nat.Coprime 10 (p ^ 2) := (Nat.Coprime.pow_left 2 h10).symm
  refine ⟨AdjoinRoot.of (P8poly p) (((10 : ℕ) : ZMod (p ^ 2))⁻¹), ?_⟩
  have h1 : ((10 : ℕ) : ZMod (p ^ 2)) * ((10 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 10 hc
  have h3 := congrArg (AdjoinRoot.of (P8poly p)) h1
  rw [map_mul, map_one, map_natCast] at h3
  exact_mod_cast h3
lemma p_sq_zero (p : ℕ) : ((p : ℕ) : AdjoinRoot (P8poly p)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (AdjoinRoot.of (P8poly p)), ZMod.natCast_self, map_zero]
lemma coeff_mem (p : ℕ) (hp : p.Prime) (c : ZMod (p ^ 2)) (hc : (p : ZMod (p ^ 2)) * c = 0) :
    ∃ a : ZMod (p ^ 2), a * (p : ZMod (p ^ 2)) = c := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hv : ((p * c.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hc
  rw [ZMod.natCast_eq_zero_iff] at hv
  have hv' : p * p ∣ p * c.val := by rw [← pow_two]; exact hv
  obtain ⟨m, hm⟩ := (mul_dvd_mul_iff_left hp.ne_zero).1 hv'
  refine ⟨(m : ZMod (p ^ 2)), ?_⟩
  rw [← ZMod.natCast_zmod_val c, hm, Nat.cast_mul, mul_comm]
lemma ann_p (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (a : AdjoinRoot (P8poly p))
    (ha : ((p : ℕ) : AdjoinRoot (P8poly p)) * a = 0) :
    ∃ b : AdjoinRoot (P8poly p), a = ((p : ℕ) : AdjoinRoot (P8poly p)) * b := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective (g := P8poly p) a
  have hm := P8_monic p hp5
  set r := f %ₘ P8poly p with hr_def
  have hmr : AdjoinRoot.mk (P8poly p) r = AdjoinRoot.mk (P8poly p) f := by
    conv_rhs => rw [← modByMonic_add_div f (P8poly p)]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hrdeg : r.degree < 8 := by
    have := degree_modByMonic_lt f hm
    rw [degree_eq_natDegree hm.ne_zero, P8_natDegree p hp5] at this
    exact_mod_cast this
  have h0 : AdjoinRoot.mk (P8poly p) (C (p : ZMod (p ^ 2)) * r) = 0 := by
    rw [map_mul, AdjoinRoot.mk_C, map_natCast, hmr]
    exact ha
  rw [AdjoinRoot.mk_eq_zero] at h0
  have hCdeg : (C (p : ZMod (p ^ 2)) * r).degree < 8 := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    calc (C (p : ZMod (p ^ 2))).degree + r.degree ≤ 0 + r.degree := by
          gcongr
          exact degree_C_le
      _ = r.degree := zero_add _
      _ < 8 := hrdeg
  have hz := eq_zero_of_dvd p hp5 _ hCdeg h0
  have hI : r ∈ Ideal.map (C : ZMod (p ^ 2) →+* (ZMod (p ^ 2))[X])
      (Ideal.span {(p : ZMod (p ^ 2))}) := by
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [Ideal.mem_span_singleton']
    apply coeff_mem p hp
    have := congrArg (fun q => coeff q n) hz
    simpa [coeff_C_mul] using this
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hI
  obtain ⟨s, hs⟩ := hI
  refine ⟨AdjoinRoot.mk (P8poly p) s, ?_⟩
  rw [← hmr, ← hs, map_mul, AdjoinRoot.mk_C, map_natCast, mul_comm]
lemma int_zero (p : ℕ) (hp5 : 5 < p) (z : ℤ) (hz : ((z : ℤ) : AdjoinRoot (P8poly p)) = 0) :
    ((p : ℤ) ^ 2) ∣ z := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  rw [← map_intCast (AdjoinRoot.of (P8poly p)), ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at hz
  have hdeg : (C (z : ZMod (p ^ 2))).degree < 8 :=
    lt_of_le_of_lt degree_C_le (by exact_mod_cast (by norm_num : (0:ℕ) < 8))
  have h0 := eq_zero_of_dvd p hp5 _ hdeg hz
  rw [C_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact_mod_cast h0
theorem ring_exists (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ (A : Type) (_ : CommRing A) (k t : A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0
      ∧ 10 * t = 1
      ∧ ((p : ℕ) : A) ^ 2 = 0
      ∧ (∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
      ∧ (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z) := by
  obtain ⟨t, ht⟩ := ten_inv p hp hp5
  exact ⟨AdjoinRoot (P8poly p), inferInstance, AdjoinRoot.root (P8poly p), t,
    root_eq p, ht, p_sq_zero p, ann_p p hp hp5, int_zero p hp5⟩
end OMA.H4
end
section
namespace OMA.H4
open Polynomial OMA.S_oeis_a329478
lemma Tc_four (n : ℕ) : Tc (4 : ℤ) (-1) n = t n := by
  have h : (X ^ 2 + C (4 : ℤ) * X + C (-1) : ℤ[X]) = X ^ 2 + 4 * X - 1 := by
    simp only [map_neg, map_one, map_ofNat] <;> ring
  unfold Tc t
  rw [h]
lemma dvd_of_zmod (p : ℕ) (z : ℤ) (h : ((z : ℤ) : ZMod p) = 0) : ∃ c : ℤ, z = (p : ℤ) * c := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  exact ⟨c, hc⟩
lemma e_px_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (k t : A) :
    f (e_px k t) = e_px (f k) (f t) := by
  unfold e_px
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one]
lemma e_py_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (k t : A) :
    f (e_py k t) = e_py (f k) (f t) := by
  unfold e_py
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one]
lemma e_yi_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (k t : A) :
    f (e_yi k t) = e_yi (f k) (f t) := by
  unfold e_yi
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one]
lemma Fe'_eq {A : Type*} [CommRing A] (u : ℕ → ℤ) (M : ℕ) (x : A) : Fe' u M x = Fe u M x := rfl
lemma Fe_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (u : ℕ → ℤ) (M : ℕ) (x : A) :
    f (Fe u M x) = Fe u M (f x) := by
  unfold Fe
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, map_pow, map_intCast]
lemma Tc_at {A : Type*} [CommRing A] (e ei : A) (he : ei * e = 1) (n : ℕ) :
    Tc (-4 * e ^ 2) (-e ^ 4) n = e ^ (2 * n) * ((-1) ^ n * ((t n : ℤ) : A)) := by
  have s1 := Tc_scale (e ^ 2) (-4 : A) (-1) n
  rw [show e ^ 2 * (-4 : A) = -4 * e ^ 2 by ring, show (e ^ 2) ^ 2 * (-1 : A) = -e ^ 4 by ring,
    ← pow_mul, ← pow_mul, show 2 * (2 * n) = 2 * n + 2 * n by ring, pow_add] at s1
  have s2 := Tc_scale (-1 : A) 4 (-1) n
  rw [show (-1 : A) * 4 = -4 by ring, show (-1 : A) ^ 2 * (-1) = -1 by ring] at s2
  have s3 : Tc (4 : A) (-1) n = ((t n : ℤ) : A) := by
    have h := Tc_map (Int.castRingHom A) 4 (-1) n
    rw [Tc_four] at h
    simpa using h.symm
  have h3 : (-1 : A) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [s3, h3, one_mul] at s2
  have h1 : ei ^ (2 * n) * e ^ (2 * n) = 1 := by rw [← mul_pow, he, one_pow]
  have h2 : (-1 : A) ^ n * (-1 : A) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  generalize hw : (-1 : A) ^ n = w at s2 h2 ⊢
  generalize hE : e ^ (2 * n) = E at s1 h1 ⊢
  generalize hI : ei ^ (2 * n) = I at h1
  generalize hT : Tc (-4 * e ^ 2) (-e ^ 4) n = T at s1 ⊢
  generalize hT4 : Tc (-4 : A) (-1) n = T4 at s1 s2
  linear_combination (E * T4 - T) * h1 + I * s1 + E * w * s2 - E * T4 * h2
theorem H4_main (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = -1) :
    S p ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  haveI := Fact.mk hp
  obtain ⟨A, instA, k, tt, hk, ht, hpp, hann, hinj⟩ := ring_exists p hp hp5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hu0 := beta_zero
  have hu1 := beta_one
  have hur := beta_rec
  have hup := beta_prime p hp
  have hu2p := beta_two_prime p hp
  obtain ⟨c1, hc1⟩ := dvd_of_zmod p (beta (p - 1) - 1) (by
    rw [Int.cast_sub, Int.cast_one, beta_pred_prime p hp, sub_self])
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hρp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hρ, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.subset_span rfl
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have hkb : P8 (ρ k) = 0 := by
    have h := congrArg ρ hk8
    unfold P8 at h ⊢
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] using h
  have htb : 10 * ρ tt = 1 := by
    have h := congrArg ρ ht
    simpa only [map_mul, map_ofNat, map_one] using h
  have hup1B : ((beta (p - 1) : ℤ) : A ⧸ I) = 1 := by
    have h : ((beta (p - 1) - 1 : ℤ) : A ⧸ I) = 0 := by
      rw [hc1]; push_cast; rw [hρp, zero_mul]
    push_cast at h
    linear_combination h
  have heul : ((-15 : ℤ) : A ⧸ I) ^ (p / 2) = -1 := by
    obtain ⟨c, hc⟩ := dvd_of_zmod p ((-15) ^ (p / 2) + 1) (by
      rw [Int.cast_add, Int.cast_pow, Int.cast_one, ← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym, hj,
        Int.cast_neg, Int.cast_one, neg_add_cancel])
    have h : (((-15) ^ (p / 2) + 1 : ℤ) : A ⧸ I) = 0 := by
      rw [hc]; push_cast; rw [hρp, zero_mul]
    push_cast at h ⊢
    linear_combination h
  have r1 := cm_r1 (ρ k) (ρ tt) hkb htb
  have r2 := cm_r2 (ρ k) (ρ tt) hkb htb
  have r3 := cm_r3 (ρ k) (ρ tt) hkb htb
  have r4 := cm_r4 (ρ k) (ρ tt) hkb htb
  have r5 := cm_r5 (ρ k) (ρ tt) hkb htb
  have r6 := cm_r6 (ρ k) (ρ tt) hkb htb
  have r7 := cm_r7 (ρ k) (ρ tt) hkb htb
  have r8 := cm_r8 (ρ k) (ρ tt) hkb htb
  have r9 := cm_r9 (ρ k) (ρ tt) hkb htb
  have r10 := cm_r10 (ρ k) (ρ tt) hkb htb
  have r11 := cm_r11 (ρ k) (ρ tt) hkb htb
  have r12 := cm_r12 (ρ k) (ρ tt) hkb htb
  have r13 := cm_r13 (ρ k) (ρ tt) hkb htb
  have r14 := cm_r14 (ρ k) (ρ tt) hkb htb
  have hxB : Fe beta p (Xi (ρ k) (e_ip (ρ k) (ρ tt))) = 0 :=
    cyc p hp hp5 hρp beta hu0 hu1 hur hup hu2p hup1B heul (ρ k) (e_ip (ρ k) (ρ tt))
      (e_im (ρ k) (ρ tt)) (e_kp (ρ k) (ρ tt)) (e_ipp (ρ k) (ρ tt)) (e_imp (ρ k) (ρ tt))
      (e_gam (ρ k) (ρ tt)) (5 * ρ tt)
      (by linear_combination r1) (by linear_combination r2) (by linear_combination r3)
      (by linear_combination r4)
      (by unfold Xi Xi2; linear_combination r6)
      (by unfold Xi Xi2
          linear_combination r7
            - (e_kp (ρ k) (ρ tt) ^ 2 * (1 + e_kp (ρ k) (ρ tt)) * e_imp (ρ k) (ρ tt)) * r5)
      (by unfold Xi
          linear_combination r8
            + ((1 + ρ k) ^ 2 * e_im (ρ k) (ρ tt) * (1 + e_kp (ρ k) (ρ tt)) ^ 2 * e_imp (ρ k) (ρ tt)) * r5)
      r9 (by linear_combination htb)
  have hyB := y_chain p hp hp5 hρp beta hu0 hu1 hur hup hu2p hup1B (ρ k) (e_ip (ρ k) (ρ tt))
      (e_im (ρ k) (ρ tt)) (e_ka (ρ k) (ρ tt)) (e_ikp (ρ k) (ρ tt)) (e_ikm (ρ k) (ρ tt))
      (e_yi (ρ k) (ρ tt))
      (by linear_combination r1) (by linear_combination r2) (by linear_combination r10)
      (by linear_combination r11)
      (by unfold Xi Xi2; linear_combination r13)
      (by unfold Xi2; linear_combination r14 - (e_yi (ρ k) (ρ tt)) * r12)
      hxB
  have hxB' : Fe beta p (e_px (ρ k) (ρ tt)) = 0 := by
    rw [show e_px (ρ k) (ρ tt) = Xi (ρ k) (e_ip (ρ k) (ρ tt)) by unfold Xi; linear_combination r5]
    exact hxB
  have hyB' : Fe beta p (e_py (ρ k) (ρ tt)) = 0 := by
    rw [show e_py (ρ k) (ρ tt) = Xi2 (e_ka (ρ k) (ρ tt)) (e_ikm (ρ k) (ρ tt)) by
      unfold Xi2; linear_combination r12]
    exact hyB.1
  have hFx : ∃ c : A, Fe' beta p (e_px k tt) = ((p : ℕ) : A) * c := by
    apply hker
    rw [Fe'_eq, Fe_map, e_px_map]; exact hxB'
  have hFy : ∃ c : A, Fe' beta p (e_py k tt) = ((p : ℕ) : A) * c := by
    apply hker
    rw [Fe'_eq, Fe_map, e_py_map]; exact hyB'
  have hFy' : ∃ c : A, Fe' beta p (-(e_yi k tt)) = ((p : ℕ) : A) * c := by
    apply hker
    rw [Fe'_eq, Fe_map, map_neg, e_yi_map]; exact hyB.2
  have a14 := cm_r14 k tt hk8 ht
  have a15 := cm_r15 k tt hk8 ht
  have a16 := cm_r16 k tt hk8 ht
  have a17 := cm_r17 k tt hk8 ht
  have hup1A : ∃ c : A, ((beta (p - 1) : ℤ) : A) = 1 + ((p : ℕ) : A) * c := by
    refine ⟨((c1 : ℤ) : A), ?_⟩
    have h := congrArg (Int.cast : ℤ → A) hc1
    push_cast at h
    linear_combination h
  have hzero := satz_I p hp hpp hann beta hu0 hu1 hur hup1A (e_px k tt) (e_py k tt) (e_yi k tt)
    (e_ei k tt) (by linear_combination a14) (by linear_combination a15) hFy hFy' hFx
  obtain ⟨x, hx⟩ : ∃ x : A, x = e_px k tt := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : A, y = e_py k tt := ⟨_, rfl⟩
  obtain ⟨ei, hei⟩ : ∃ ei : A, ei = e_ei k tt := ⟨_, rfl⟩
  rw [← hx, ← hy] at hzero a15 a16 a17
  rw [← hei] at a15
  obtain ⟨e, he⟩ : ∃ e : A, e = 1 + y * x := ⟨_, rfl⟩
  have hee : ei * e = 1 := by rw [he]; linear_combination a15
  have hbh : bh x y = -4 * e ^ 2 := by
    unfold bh; rw [he]; linear_combination a16
  have h4 : (4 : A) * (25 * tt ^ 2) = 1 := by linear_combination (10 * tt + 1) * ht
  have hch : ch x y = -e ^ 4 := by
    have h4ch : 4 * ch x y = -4 * e ^ 4 := by
      have hid : 4 * ch x y = bh x y ^ 2 - (y - x) ^ 2 * e ^ 2 := by
        unfold bh ch phi; rw [he]; ring
      rw [hid, hbh]
      linear_combination (-(e ^ 2)) * a17 + (20 * e ^ 2 * (e + 1 + x * y)) * he
    linear_combination (25 * tt ^ 2) * h4ch - (ch x y + e ^ 4) * h4
  have hNN : eval x (NN beta (X : A[X]) (C y) p) = e ^ (2 * (p - 1)) * ((S p : ℤ) : A) := by
    have h := NN_map (evalRingHom x) beta (X : A[X]) (C y) p
    simp only [coe_evalRingHom, eval_X, eval_C] at h
    rw [h]
    unfold NN S
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hee' : ee x y = e := by unfold ee; rw [he]
    rw [hbh, hch, hee', Tc_at e ei hee n, show 2 * (p - 1) = 2 * n + 2 * (p - 1 - n) by omega, pow_add]
    push_cast
    ring
  rw [hNN] at hzero
  have hS : ((S p : ℤ) : A) = 0 :=
    unit_pow_cancel e ei _ (by linear_combination hee) (2 * (p - 1)) hzero
  exact (Int.modEq_zero_iff_dvd).mpr (hinj (S p) hS)
end OMA.H4
end
section
namespace OMA.H4
open Polynomial
def afP {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 8 + x ^ 7 + 7 * x ^ 6 - 7 * x ^ 5 + 7 * x ^ 3 + 7 * x ^ 2 - x + 1
def afdP {R : Type*} [CommRing R] (x : R) : R :=
  8 * x ^ 7 + 7 * x ^ 6 + 42 * x ^ 5 - 35 * x ^ 4 + 21 * x ^ 2 + 14 * x - 1
def afU {R : Type*} [CommRing R] (x : R) : R :=
  1848 * x ^ 6 + 2233 * x ^ 5 + 10073 * x ^ 4 - 5166 * x ^ 3 - 3668 * x ^ 2 + 4697 * x + 5919
def afV {R : Type*} [CommRing R] (x : R) : R :=
  -231 * x ^ 7 - 308 * x ^ 6 - 1673 * x ^ 5 + 1120 * x ^ 4 + 700 * x ^ 3 - 1617 * x ^ 2
    - 2356 * x - 81
def afQ {R : Type*} [CommRing R] (x h : R) : R :=
  28 * x ^ 6 - 56 * x ^ 5 * h + 21 * x ^ 5 + 70 * x ^ 4 * h ^ 2 - 35 * x ^ 4 * h + 105 * x ^ 4
    - 56 * x ^ 3 * h ^ 3 + 35 * x ^ 3 * h ^ 2 - 140 * x ^ 3 * h - 70 * x ^ 3 + 28 * x ^ 2 * h ^ 4
    - 21 * x ^ 2 * h ^ 3 + 105 * x ^ 2 * h ^ 2 + 70 * x ^ 2 * h - 8 * x * h ^ 5 + 7 * x * h ^ 4
    - 42 * x * h ^ 3 - 35 * x * h ^ 2 + 21 * x + h ^ 6 - h ^ 5 + 7 * h ^ 4 + 7 * h ^ 3 - 7 * h + 7
lemma afBez {R : Type*} [CommRing R] (x : R) : afU x * afP x + afV x * afdP x = 6000 := by
  unfold afU afP afV afdP
  ring
lemma afTaylor {R : Type*} [CommRing R] (x h : R) :
    afP (x - h) = afP x - h * afdP x + h ^ 2 * afQ x h := by
  unfold afP afdP afQ
  ring
lemma afP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (afP x) = afP (f x) := by
  simp only [afP, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
def frobOf {Q : Type*} [CommRing Q] (p : ℕ) (hp : p.Prime) (hpQ : ((p : ℕ) : Q) = 0) :
    Q →+* Q where
  toFun x := x ^ p
  map_one' := one_pow p
  map_mul' x y := mul_pow x y p
  map_zero' := zero_pow hp.ne_zero
  map_add' x y := by
    show (x + y) ^ p = x ^ p + y ^ p
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x y
    rw [hr, hpQ, zero_mul, zero_mul, zero_mul, add_zero]
lemma frobOf_apply {Q : Type*} [CommRing Q] (p : ℕ) (hp : p.Prime) (hpQ : ((p : ℕ) : Q) = 0)
    (x : Q) : frobOf p hp hpQ x = x ^ p := rfl
lemma quot_p_zero {A : Type*} [CommRing A] (p : ℕ) :
    ((p : ℕ) : A ⧸ Ideal.span {((p : ℕ) : A)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})) p,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)
lemma afL1core {A : Type*} [CommRing A] (p : ℕ) (x c Ri : A)
    (hc : afP x = ((p : ℕ) : A) * c) (hR : 6000 * Ri = 1) (hp2 : ((p : ℕ) : A) ^ 2 = 0) :
    ∃ k₁ : A, afP k₁ = 0 ∧ ∃ d : A, k₁ = x + ((p : ℕ) : A) * d := by
  have hw : (afV x * (6000 + afU x * (p : A) * c) * Ri ^ 2) * afdP x = 1 := by
    linear_combination (6000 + afU x * (p : A) * c) * Ri ^ 2 * afBez x
      - (6000 + afU x * (p : A) * c) * Ri ^ 2 * afU x * hc + (6000 * Ri + 1) * hR
      - (afU x) ^ 2 * c ^ 2 * Ri ^ 2 * hp2
  refine ⟨x - (p : A) * c * (afV x * (6000 + afU x * (p : A) * c) * Ri ^ 2), ?_,
    -(c * (afV x * (6000 + afU x * (p : A) * c) * Ri ^ 2)), by ring⟩
  linear_combination afTaylor x ((p : A) * c * (afV x * (6000 + afU x * (p : A) * c) * Ri ^ 2))
    + hc - (p : A) * c * hw
    + c ^ 2 * (afV x * (6000 + afU x * (p : A) * c) * Ri ^ 2) ^ 2
      * afQ x ((p : A) * c * (afV x * (6000 + afU x * (p : A) * c) * Ri ^ 2)) * hp2
lemma afL1 {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (k Ri : A) (hk : afP k = 0)
    (hR : 6000 * Ri = 1) (hp2 : ((p : ℕ) : A) ^ 2 = 0) :
    ∃ k₁ : A, afP k₁ = 0 ∧ ∃ d : A, k₁ = k ^ p + ((p : ℕ) : A) * d := by
  have hpQ := quot_p_zero (A := A) p
  have hF : (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})) (afP (k ^ p)) = 0 := by
    calc (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})) (afP (k ^ p))
        = afP (frobOf p hp hpQ (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) k)) := by
          rw [afP_map, map_pow, frobOf_apply]
      _ = frobOf p hp hpQ (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) (afP k)) := by
          rw [afP_map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})),
            afP_map (frobOf p hp hpQ)]
      _ = 0 := by rw [hk, map_zero, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hF
  obtain ⟨c, hc⟩ := hF
  exact afL1core p (k ^ p) c Ri hc hR hp2
lemma afL2 {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime)
    (f : (ZMod (p ^ 2))[X] →+* A) (hsurj : Function.Surjective f) (σ : A →+* A) (r : A)
    (hr : f X = r) (d : A) (hσ : σ r = r ^ p + ((p : ℕ) : A) * d) :
    ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b := by
  intro a
  obtain ⟨g, rfl⟩ := hsurj a
  have hpQ := quot_p_zero (A := A) p
  have hφ : ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})).comp σ).comp f
      = (frobOf p hp hpQ).comp ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})).comp f) := by
    apply Polynomial.ringHom_ext' (RingHom.ext_zmod _ _)
    simp only [RingHom.comp_apply]
    rw [hr, hσ, frobOf_apply, map_add, map_pow, map_mul, map_natCast, hpQ, zero_mul, add_zero]
  have h2 := RingHom.congr_fun hφ g
  simp only [RingHom.comp_apply, frobOf_apply] at h2
  rw [← map_pow (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h2
  obtain ⟨b, hb⟩ := h2
  exact ⟨b, by linear_combination hb⟩
lemma eval₂_P8 {S : Type*} [CommRing S] (p : ℕ) (f : ZMod (p ^ 2) →+* S) (x : S) :
    (P8poly p).eval₂ f x = afP x := by
  simp only [P8poly, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_ofNat, afP]
  try ring
lemma sigma_exists (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ σ : AdjoinRoot (P8poly p) →+* AdjoinRoot (P8poly p),
      ∀ a : AdjoinRoot (P8poly p), ∃ b : AdjoinRoot (P8poly p),
        σ a = a ^ p + ((p : ℕ) : AdjoinRoot (P8poly p)) * b := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 (by omega)
  have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp (by norm_num)).2 (by omega)
  have hc : Nat.Coprime 6000 (p ^ 2) := by
    have e : (6000 : ℕ) = 2 ^ 4 * 3 * 5 ^ 3 := by norm_num
    rw [e]
    exact (Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right 4 h2) h3) (Nat.Coprime.pow_right 3 h5))).symm
  have h1 : ((6000 : ℕ) : ZMod (p ^ 2)) * ((6000 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 6000 hc
  have h1' := congrArg (AdjoinRoot.of (P8poly p)) h1
  rw [map_mul, map_one, map_natCast] at h1'
  have hR : (6000 : AdjoinRoot (P8poly p))
      * AdjoinRoot.of (P8poly p) (((6000 : ℕ) : ZMod (p ^ 2))⁻¹) = 1 := by
    exact_mod_cast h1'
  have hroot : afP (AdjoinRoot.root (P8poly p)) = 0 := by
    have := root_eq p
    simp only [afP]
    linear_combination this
  obtain ⟨k₁, hk₁, d, hd⟩ := afL1 p hp (AdjoinRoot.root (P8poly p)) _ hroot hR (p_sq_zero p)
  have hev : (P8poly p).eval₂ (algebraMap (ZMod (p ^ 2)) (AdjoinRoot (P8poly p))) k₁ = 0 := by
    rw [eval₂_P8]
    exact hk₁
  refine ⟨AdjoinRoot.lift (algebraMap (ZMod (p ^ 2)) (AdjoinRoot (P8poly p))) k₁ hev,
    afL2 p hp (AdjoinRoot.mk (P8poly p)) AdjoinRoot.mk_surjective _
      (AdjoinRoot.root (P8poly p)) AdjoinRoot.mk_X d ?_⟩
  rw [AdjoinRoot.lift_root]
  exact hd
theorem ring_exists_sigma (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ (A : Type) (_ : CommRing A) (k t : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0
      ∧ 10 * t = 1
      ∧ ((p : ℕ) : A) ^ 2 = 0
      ∧ (∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
      ∧ (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z)
      ∧ (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) := by
  obtain ⟨t, ht⟩ := ten_inv p hp hp5
  obtain ⟨σ, hσ⟩ := sigma_exists p hp hp5
  exact ⟨AdjoinRoot (P8poly p), inferInstance, AdjoinRoot.root (P8poly p), t, σ,
    root_eq p, ht, p_sq_zero p, ann_p p hp hp5, int_zero p hp5, hσ⟩
end OMA.H4
end
section
namespace OMA.H4
open OMA.S_oeis_a329478
lemma choose_add_self_mod (p i : ℕ) (hp : p.Prime) (hi : i < p) :
    (((p + i).choose i : ℕ) : ZMod p) = 1 := by
  haveI := Fact.mk hp
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + i) (k := i) (p := p))
  have h1 : (p + i) % p = i := by
    first
    | rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    | simp [Nat.mod_eq_of_lt hi]
  have h2 : i % p = i := Nat.mod_eq_of_lt hi
  have h3 : (p + i) / p = 1 := by
    rw [show p + i = i + p * 1 by ring, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hi]
  have h4 : i / p = 0 := Nat.div_eq_of_lt hi
  rw [h1, h2, h3, h4, Nat.choose_self, Nat.choose_zero_right] at h
  simpa using h
lemma choose_pred_mod (p : ℕ) (hp : p.Prime) :
    ∀ k, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  have h2le := hp.two_le
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := Nat.choose_succ_succ' (p - 1) k
    rw [show p - 1 + 1 = p by omega] at h
    have hd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have h' := congrArg (Nat.cast : ℕ → ZMod p) h
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, Nat.cast_add, ih (by omega)] at h'
    rw [pow_succ]
    linear_combination -h'
lemma sum_inv_zero (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
  haveI := Fact.mk hp
  have h2le := hp.two_le
  have hrefl : ∑ j ∈ Finset.range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹
      = ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ :=
    Finset.sum_range_reflect (fun i => (((i + 1 : ℕ) : ZMod p))⁻¹) (p - 1)
  have hneg : ∑ j ∈ Finset.range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹
      = -∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hc : ((p - 1 - 1 - j + 1 : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hs : (p - 1 - 1 - j + 1) + (j + 1) = p := by omega
      have h0 := congrArg (Nat.cast : ℕ → ZMod p) hs
      rw [Nat.cast_add (p - 1 - 1 - j + 1) (j + 1), ZMod.natCast_self] at h0
      linear_combination h0
    rw [hc, inv_neg]
  rw [hneg] at hrefl
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h3 : (2 : ZMod p) * ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
    linear_combination -hrefl
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h h2
  · exact h
theorem beta_pred_prime_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ((beta (p - 1) : ℤ) : ZMod (p ^ 2)) = 1 := by
  haveI := Fact.mk hp
  have h2le := hp.two_le
  have hsplit : beta (p - 1) = 1 + ∑ i ∈ Finset.range (p - 1),
      (((p - 1).choose (i + 1) ^ 2 * (p + i).choose (i + 1) : ℕ) : ℤ) := by
    unfold beta
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [show p - 1 + (i + 1) = p + i by omega]
  have hdvd : ∀ i, i < p - 1 → p ∣ (p + i).choose (i + 1) :=
    fun i hi => hp.dvd_choose (by omega) (by omega) (by omega)
  have hmi : ∀ i, i < p - 1 → (i + 1) * ((p + i).choose (i + 1) / p) = (p + i).choose i := by
    intro i hi
    obtain ⟨k, hk⟩ := hdvd i hi
    have h := Nat.choose_succ_right_eq (p + i) i
    rw [hk, Nat.add_sub_cancel] at h
    rw [hk, Nat.mul_div_cancel_left k hp.pos]
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p * ((i + 1) * k) = p * k * (i + 1) := by ring
      _ = (p + i).choose i * p := h
      _ = p * (p + i).choose i := by ring
  have hsum : ∑ i ∈ Finset.range (p - 1),
      (((p - 1).choose (i + 1) ^ 2 * (p + i).choose (i + 1) : ℕ) : ℤ)
      = (p : ℤ) * ∑ i ∈ Finset.range (p - 1),
        (((p - 1).choose (i + 1) ^ 2 * ((p + i).choose (i + 1) / p) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨k, hk⟩ := hdvd i hi
    rw [hk, Nat.mul_div_cancel_left k hp.pos]
    push_cast
    ring
  have hterm : ∀ i ∈ Finset.range (p - 1),
      ((((p - 1).choose (i + 1) ^ 2 * ((p + i).choose (i + 1) / p) : ℕ) : ℤ) : ZMod p)
        = (((i + 1 : ℕ) : ZMod p))⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hc := choose_pred_mod p hp (i + 1) (by omega)
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) (hmi i hi)
    rw [Nat.cast_mul, choose_add_self_mod p i hp (by omega)] at h1
    have hm' := eq_inv_of_mul_eq_one_right h1
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, hc, hm', ← pow_mul,
      (Even.neg_one_pow ⟨i + 1, by ring⟩ : (-1 : ZMod p) ^ ((i + 1) * 2) = 1), one_mul]
  have hZ : (p : ℤ) ∣ ∑ i ∈ Finset.range (p - 1),
      (((p - 1).choose (i + 1) ^ 2 * ((p + i).choose (i + 1) / p) : ℕ) : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sum, Finset.sum_congr rfl hterm]
    exact sum_inv_zero p hp hp2
  obtain ⟨c, hc⟩ := hZ
  have hz : ((p : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hsplit, hsum, hc]
  push_cast
  linear_combination (c : ZMod (p ^ 2)) * hz
end OMA.H4
end
section
namespace OMA.H4
open Polynomial OMA.S_oeis_a329478
set_option maxHeartbeats 1000000 in
theorem satz3 {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hann : ∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (σ : A →+* A) (x y ei δx δy Sv : A) (hei : ei * (1 + y * x) = 1)
    (hσx : σ x = x ^ p - ((p : ℕ) : A) * δx) (hσy : σ y = y ^ p - ((p : ℕ) : A) * δy)
    (hmx : mfr σ p u x = 0) (hmy : mfr σ p u y = 0)
    (hN : eval x (NN u (X : A[X]) (C y) p) = (1 + y * x) ^ (2 * (p - 1)) * Sv) :
    Sv * σ (1 + y * x) = (1 + y * x) * Fe u p x * Fe u p y := by
  have hp2 := hp.two_le
  have h0 := congrArg (evalRingHom x) (satz2 p hp hp5 hpp hann u hu0 hu1 hur hup1z y)
  simp only [ee, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, coe_evalRingHom, eval_X,
    eval_C, eval_FF, eval_TT] at h0
  rw [hN] at h0
  unfold mfr at hmx hmy
  rw [hσx] at hmx
  rw [hσy] at hmy
  rw [map_add, map_one, map_mul, hσx, hσy]
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : A) (y * x)
  rw [one_pow, mul_pow] at hr
  rw [mul_pow] at h0
  have hEQ : (1 + y * x) * ((1 + y * x) * (1 + y * x) ^ (2 * (p - 1)))
      = (1 + y * x) ^ p * (1 + y * x) ^ p := by
    rw [← pow_add, ← pow_succ', ← pow_succ', show 2 * (p - 1) + 1 + 1 = p + p by omega]
  have hQi : ei ^ (2 * (p - 1)) * (1 + y * x) ^ (2 * (p - 1)) = 1 := by
    rw [← mul_pow, hei, one_pow]
  generalize (1 + y * x) ^ (2 * (p - 1)) = Q at h0 hEQ hQi
  generalize (1 + y * x) ^ p = E at h0 hEQ hr
  generalize 1 + y * x = e at h0 hEQ hei ⊢
  generalize ei ^ (2 * (p - 1)) = Qi at hQi
  generalize x ^ p = xp at h0 hmx hr ⊢
  generalize y ^ p = yp at h0 hmy hr ⊢
  generalize Fe u p x = Fx at h0 hmx ⊢
  generalize Fe u p y = Fy at h0 hmy ⊢
  generalize Te p u x = Tx at h0 hmx
  generalize Te p u y = Ty at h0 hmy
  generalize ((p : ℕ) : A) = P at h0 hmx hmy hr hpp ⊢
  have hk : e * Q * (Sv * (1 + (yp - P * δy) * (xp - P * δx)) - e * Fx * Fy) = 0 := by
    linear_combination (1 + (yp - P * δy) * (xp - P * δx)) * h0 - (Fx * Fy) * hEQ
      - ((1 + (yp - P * δy) * (xp - P * δx)) * yp * Fy) * hmx
      - ((1 + (yp - P * δy) * (xp - P * δx)) * xp * Fx) * hmy
      + (Fx * Fy * (2 * (1 + (yp - P * δy) * (xp - P * δx)) - E - (1 + yp * xp + P * (y * x * r))))
        * hr
      + (Fx * Fy * (-(y * x * r + yp * δx + xp * δy) ^ 2
          + δx * δy * (1 + xp * yp + 2 * P * (y * x * r) + P * (yp * δx + xp * δy)))) * hpp
  linear_combination (-(Sv * (1 + (yp - P * δy) * (xp - P * δx)) - e * Fx * Fy)) * hQi
    + (-(Sv * (1 + (yp - P * δy) * (xp - P * δx)) - e * Fx * Fy) * Qi * Q) * hei
    + (Qi * ei) * hk
set_option maxHeartbeats 1000000 in
lemma az_unit {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpB : ((p : ℕ) : B) = 0)
    (k k1 x Z X1 Xk g im im1 ix iL iL1 t : B)
    (h_ix : x * ix = 1) (h_im : im * (1 - k) = 1) (h_im1 : im1 * (1 - k1) = 1)
    (h_iL : iL * (1 - 4 * k - k ^ 2) = 1) (h_iL1 : iL1 * (1 - 4 * k1 - k1 ^ 2) = 1)
    (h_xZ : x * Z = -1) (h_X1 : X1 * Xk = -1)
    (h_g : g * ((1 - k) * (1 - k1)) = (1 + k) ^ 2 * (1 + k1) ^ 2 * x)
    (h_g2 : g ^ 2 - g + 4 = 0) (ht : 10 * t = 1)
    (h_s6 : -4 * g * (1 + k1 - k1 ^ 2) * (1 + k - k ^ 2)
      = (1 - g) * (1 - 4 * k1 - k1 ^ 2) * (1 - 4 * k - k ^ 2))
    (heul : (-15 : B) ^ (p / 2) = 1) :
    IsUnit ((1 - 4 * k1 - k1 ^ 2) ^ p * X1 ^ p * (1 - k1) ^ (p - 1) * (1 - 4 * k - k ^ 2) ^ p
        * x ^ p * (1 - k) ^ (p - 1)
      - 4 * (1 + k1 - k1 ^ 2) ^ p * Z ^ p * (1 + k1) ^ (2 * (p - 1)) * x ^ (3 * p - 1)
        * (1 + k - k ^ 2) ^ p * X1 ^ p * (1 + k) ^ (2 * (p - 1))) := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : p - 1 + 1 = p := by omega
  have h2p : (2 : B) ^ p = 2 := by
    have h := add_pow_p p hp hpB (1 : B) 1
    rw [one_pow] at h
    have e2 : (1 : B) + 1 = 2 := by norm_num
    rw [e2] at h
    exact h
  have hgi : g * ((1 - g) * (25 * t ^ 2)) = 1 := by
    linear_combination (-(25 * t ^ 2)) * h_g2 + (10 * t + 1) * ht
  have hw2 : (2 * g - 1) ^ 2 = -15 := by linear_combination 4 * h_g2
  have hwp1 : (2 * g - 1) ^ (p - 1) = 1 := by
    have h2 : 2 * (p / 2) = p - 1 := by obtain ⟨m, hm⟩ := hodd; omega
    rw [← h2, pow_mul, hw2, heul]
  have hwp : (2 * g - 1) ^ p = 2 * g - 1 := by
    rw [← hp1, pow_succ, hwp1, one_mul]
  have hgp : g ^ p = g := by
    have h := sub_pow_p p hp hp2 hpB (2 * g) 1
    rw [hwp, mul_pow, h2p, one_pow] at h
    linear_combination (-(5 * t)) * h + (-(g ^ p - g)) * ht
  have hgq : g ^ (p - 1) = 1 := by
    have h : g ^ (p - 1) * g = g := by rw [← pow_succ, hp1, hgp]
    linear_combination ((1 - g) * (25 * t ^ 2)) * h + (1 - g ^ (p - 1)) * hgi
  have hxZp : x ^ p * Z ^ p = -1 := by rw [← mul_pow, h_xZ, hodd.neg_one_pow]
  have hX1p : X1 ^ p * Xk ^ p = -1 := by rw [← mul_pow, h_X1, hodd.neg_one_pow]
  have hx3 : x ^ (3 * p - 1) = x ^ p * x ^ p * x ^ (p - 1) := by
    rw [← pow_add, ← pow_add, show p + p + (p - 1) = 3 * p - 1 by omega]
  have hgaa : g ^ (p - 1) * (1 - k) ^ (p - 1) * (1 - k1) ^ (p - 1)
      = (1 + k) ^ (2 * (p - 1)) * (1 + k1) ^ (2 * (p - 1)) * x ^ (p - 1) := by
    have h := congrArg (fun z => z ^ (p - 1)) h_g
    simp only [mul_pow, ← pow_mul] at h
    linear_combination h
  have hs6p : -4 * g * (1 + k1 - k1 ^ 2) ^ p * (1 + k - k ^ 2) ^ p
      = (1 - g) * (1 - 4 * k1 - k1 ^ 2) ^ p * (1 - 4 * k - k ^ 2) ^ p := by
    have h := congrArg (fun z => z ^ p) h_s6
    simp only [mul_pow] at h
    have h4 : (-4 : B) ^ p = -4 := by
      rw [hodd.neg_pow, show (4 : B) = 2 * 2 by norm_num, mul_pow, h2p]
    have h1g : (1 - g) ^ p = 1 - g := by rw [sub_pow_p p hp hp2 hpB, one_pow, hgp]
    rw [h4, h1g, hgp] at h
    exact h
  have uL : IsUnit (1 - 4 * k - k ^ 2) := IsUnit.of_mul_eq_one iL (by linear_combination h_iL)
  have uL1 : IsUnit (1 - 4 * k1 - k1 ^ 2) := IsUnit.of_mul_eq_one iL1 (by linear_combination h_iL1)
  have ux : IsUnit x := IsUnit.of_mul_eq_one ix h_ix
  have ua : IsUnit (1 - k) := IsUnit.of_mul_eq_one im (by linear_combination h_im)
  have ua1 : IsUnit (1 - k1) := IsUnit.of_mul_eq_one im1 (by linear_combination h_im1)
  have uw : IsUnit (2 * g - 1) := IsUnit.of_mul_eq_one ((2 * g - 1) ^ (p - 2))
    (by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hwp1])
  have hR : IsUnit ((1 - 4 * k - k ^ 2) ^ p * (1 - 4 * k1 - k1 ^ 2) ^ p * x ^ p
      * (1 - k) ^ (p - 1) * (1 - k1) ^ (p - 1) * (2 * g - 1)) :=
    (((((uL.pow p).mul (uL1.pow p)).mul (ux.pow p)).mul (ua.pow (p - 1))).mul
      (ua1.pow (p - 1))).mul uw
  obtain ⟨W, hW⟩ : ∃ W : B, W = (1 - 4 * k1 - k1 ^ 2) ^ p * X1 ^ p * (1 - k1) ^ (p - 1)
        * (1 - 4 * k - k ^ 2) ^ p * x ^ p * (1 - k) ^ (p - 1)
      - 4 * (1 + k1 - k1 ^ 2) ^ p * Z ^ p * (1 + k1) ^ (2 * (p - 1)) * x ^ (3 * p - 1)
        * (1 + k - k ^ 2) ^ p * X1 ^ p * (1 + k) ^ (2 * (p - 1)) := ⟨_, rfl⟩
  rw [← hW]
  have hmain : W * (g * (-(Xk ^ p))) = (1 - 4 * k - k ^ 2) ^ p * (1 - 4 * k1 - k1 ^ 2) ^ p * x ^ p
      * (1 - k) ^ (p - 1) * (1 - k1) ^ (p - 1) * (2 * g - 1) := by
    rw [hW, hx3]
    generalize (1 - 4 * k1 - k1 ^ 2) ^ p = L1p at hs6p ⊢
    generalize (1 - 4 * k - k ^ 2) ^ p = Lp0 at hs6p ⊢
    generalize (1 + k1 - k1 ^ 2) ^ p = M1p at hs6p ⊢
    generalize (1 + k - k ^ 2) ^ p = Mp0 at hs6p ⊢
    generalize X1 ^ p = X1p at hX1p ⊢
    generalize Xk ^ p = Xkp at hX1p ⊢
    generalize x ^ p = xp at hxZp ⊢
    generalize Z ^ p = Zp at hxZp ⊢
    generalize x ^ (p - 1) = xq at hgaa ⊢
    generalize (1 - k) ^ (p - 1) = A0 at hgaa ⊢
    generalize (1 - k1) ^ (p - 1) = A1 at hgaa ⊢
    generalize (1 + k) ^ (2 * (p - 1)) = B0 at hgaa ⊢
    generalize (1 + k1) ^ (2 * (p - 1)) = B1 at hgaa ⊢
    generalize g ^ (p - 1) = gq at hgaa hgq
    linear_combination
      (-g * (L1p * A1 * Lp0 * xp * A0) + 4 * g * M1p * Zp * B1 * xp * xp * xq * Mp0 * B0) * hX1p
      + (-4 * g * M1p * Mp0 * B1 * B0 * xp * xq) * hxZp
      + (-(B1 * B0 * xp * xq)) * hs6p
      + ((1 - g) * L1p * Lp0 * xp) * hgaa
      + (-((1 - g) * L1p * Lp0 * xp * A0 * A1)) * hgq
  have h3 : IsUnit (W * (g * (-(Xk ^ p)))) := by rw [hmain]; exact hR
  exact isUnit_of_mul_isUnit_left h3
set_option maxHeartbeats 4000000 in
theorem satzA (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1) :
    ∃ (A : Type) (_ : CommRing A) (k t : A) (σ : A →+* A),
      P8 k = 0 ∧ 10 * t = 1 ∧ ((p : ℕ) : A) ^ 2 = 0
      ∧ (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z)
      ∧ (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b)
      ∧ ((S p : ℤ) : A) * σ (1 + e_py k t * e_px k t)
          = (1 + e_py k t * e_px k t) * Fe beta p (e_px k t) * Fe beta p (e_py k t) := by
  haveI := Fact.mk hp
  obtain ⟨A, instA, k, tt, σ, hk, ht, hpp, hann, hinj, hσ⟩ := ring_exists_sigma p hp hp5
  have hp2 : p ≠ 2 := by omega
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  refine ⟨A, instA, k, tt, σ, hk8, ht, hpp, hinj, hσ, ?_⟩
  have hu0 := beta_zero
  have hu1 := beta_one
  have hur := beta_rec
  have hup := beta_prime p hp
  have hu2p := beta_two_prime p hp
  have hup1z := beta_pred_prime_sq p hp hp2
  have hδ : ∀ a : A, ∃ δ : A, σ a = a ^ p - ((p : ℕ) : A) * δ := by
    intro a
    obtain ⟨b, hb⟩ := hσ a
    exact ⟨-b, by rw [hb]; ring⟩
  have hμ : ∀ a : A, ∃ m : A, mfr σ p beta a = ((p : ℕ) : A) * m := by
    intro a
    obtain ⟨b, hb⟩ := hσ a
    exact ⟨a ^ p * Te p beta a - Fe beta p a * b, by unfold mfr; rw [hb]; ring⟩
  have r1 := cm_r1 k tt hk8 ht
  have r2 := cm_r2 k tt hk8 ht
  have r3 := cm_r3 k tt hk8 ht
  have r4 := cm_r4 k tt hk8 ht
  have r5 := cm_r5 k tt hk8 ht
  have r6 := cm_r6 k tt hk8 ht
  have r7 := cm_r7 k tt hk8 ht
  have r8 := cm_r8 k tt hk8 ht
  have r9 := cm_r9 k tt hk8 ht
  have r10 := cm_r10 k tt hk8 ht
  have r11 := cm_r11 k tt hk8 ht
  have r12 := cm_r12 k tt hk8 ht
  have r13 := cm_r13 k tt hk8 ht
  have r15 := cm_r15 k tt hk8 ht
  have r16 := cm_r16 k tt hk8 ht
  have r17 := cm_r17 k tt hk8 ht
  have s2 := cm_s2 k tt hk8 ht
  have s3 := cm_s3 k tt hk8 ht
  have s4 := cm_s4 k tt hk8 ht
  have s5 := cm_s5 k tt hk8 ht
  have s6 := cm_s6 k tt hk8 ht
  generalize e_ip k tt = ip at r1 r5
  generalize e_im k tt = im at r2 r6 r8 r13
  generalize e_kp k tt = k1 at r3 r4 r6 r7 r8 s4 s6
  generalize e_ipp k tt = ip1 at r3 r6
  generalize e_imp k tt = im1 at r4 r7 r8
  generalize e_px k tt = x at r5 r7 r8 r15 r16 r17 s2 ⊢
  generalize e_gam k tt = g at r8 r9 s6
  generalize e_py k tt = y at r12 r15 r16 r17 ⊢
  generalize e_ka k tt = kk at r10 r11 r12 r13 s5
  generalize e_ikp k tt = ikp at r10 r13
  generalize e_ikm k tt = ikm at r11 r12
  generalize e_ei k tt = ei at r15
  generalize f_ix k tt = ix at s2
  generalize f_iL k tt = iL at s3
  generalize f_iL1 k tt = iL1 at s4
  generalize f_iLk k tt = iLk at s5
  have R1 : ip * (1 + k) = 1 := by linear_combination r1
  have R3 : ip1 * (1 + k1) = 1 := by linear_combination r3
  have R5 : Xi k ip = x := by unfold Xi; linear_combination -r5
  have R6 : Xi k1 ip1 = Xi2 k im := by unfold Xi Xi2; linear_combination r6
  have R7 : x * Xi2 k1 im1 = -1 := by unfold Xi2; linear_combination r7
  have R10 : ikp * (1 + kk) = 1 := by linear_combination r10
  have R12 : Xi2 kk ikm = y := by unfold Xi2; linear_combination -r12
  have R13 : Xi2 k im * Xi kk ikp = -1 := by unfold Xi Xi2; linear_combination r13
  obtain ⟨δk, hσk⟩ := hδ k
  obtain ⟨δk1, hσk1⟩ := hδ k1
  obtain ⟨δkk, hσkk⟩ := hδ kk
  obtain ⟨δx, hσx⟩ := hδ x
  obtain ⟨δy, hσy⟩ := hδ y
  obtain ⟨δ1, hσ1⟩ := hδ (Xi2 k im)
  have Tk := transport p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ k ip im δk R1 r2 hσk
  have Tk1 := transport p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ k1 ip1 im1 δk1 R3 r4 hσk1
  have Tkk := transport p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ kk ikp ikm δkk R10 r11 hσkk
  have Rx := mfr_reflect p hp hp5 hpp beta hu0 hu1 hur hup1z σ x (Xi2 k1 im1) δx R7 hσx
  have R1r := mfr_reflect p hp hp5 hpp beta hu0 hu1 hur hup1z σ (Xi2 k im) (Xi kk ikp) δ1 R13 hσ1
  rw [R5] at Tk
  rw [R6] at Tk1
  rw [R12] at Tkk
  generalize Xi2 k im = X1 at Tk Tk1 R1r R13
  generalize Xi2 k1 im1 = Z at Tk1 Rx R7
  generalize Xi kk ikp = Xk at Tkk R1r R13
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hρp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hρ, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.subset_span rfl
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have heul : (-15 : A ⧸ I) ^ (p / 2) = 1 := by
    obtain ⟨c, hc⟩ := dvd_of_zmod p ((-15) ^ (p / 2) - 1) (by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_one, ← legendreSym.eq_pow,
        jacobiSym.legendreSym.to_jacobiSym, hj, Int.cast_one, sub_self])
    have h : (((-15) ^ (p / 2) - 1 : ℤ) : A ⧸ I) = 0 := by
      rw [hc]; push_cast; rw [hρp, zero_mul]
    push_cast at h
    linear_combination h
  obtain ⟨W, hW⟩ : ∃ W : A, W = (1 - 4 * k1 - k1 ^ 2) ^ p * X1 ^ p * (1 - k1) ^ (p - 1)
        * (1 - 4 * k - k ^ 2) ^ p * x ^ p * (1 - k) ^ (p - 1)
      - 4 * (1 + k1 - k1 ^ 2) ^ p * Z ^ p * (1 + k1) ^ (2 * (p - 1)) * x ^ (3 * p - 1)
        * (1 + k - k ^ 2) ^ p * X1 ^ p * (1 + k) ^ (2 * (p - 1)) := ⟨_, rfl⟩
  have hWm : W * mfr σ p beta x = 0 := by
    rw [hW]
    generalize mfr σ p beta x = mx at Tk Rx ⊢
    generalize mfr σ p beta X1 = m1 at Tk Tk1
    generalize mfr σ p beta Z = mz at Tk1 Rx
    generalize (1 - 4 * k1 - k1 ^ 2) ^ p = L1p at Tk1 ⊢
    generalize X1 ^ p = X1p at Tk Tk1 ⊢
    generalize (1 - k1) ^ (p - 1) = A1 at Tk1 ⊢
    generalize (1 - 4 * k - k ^ 2) ^ p = Lp0 at Tk ⊢
    generalize x ^ p = xp at Tk ⊢
    generalize (1 - k) ^ (p - 1) = A0 at Tk ⊢
    generalize (1 + k1 - k1 ^ 2) ^ p = M1p at Tk1 ⊢
    generalize Z ^ p = Zp at Tk1 ⊢
    generalize (1 + k1) ^ (2 * (p - 1)) = B1 at Tk1 ⊢
    generalize x ^ (3 * p - 1) = x3 at Rx ⊢
    generalize (1 + k - k ^ 2) ^ p = Mp0 at Tk ⊢
    generalize (1 + k) ^ (2 * (p - 1)) = B0 at Tk ⊢
    linear_combination (-(Lp0 * xp * A0 * (L1p * X1p * A1))) * Rx
      + (-(2 * x3 * (M1p * Zp * B1))) * Tk + (-(x3 * (Lp0 * xp * A0))) * Tk1
  have hiL : iL * (1 - 4 * k - k ^ 2) = 1 := by linear_combination s3
  have hiL1 : iL1 * (1 - 4 * k1 - k1 ^ 2) = 1 := by linear_combination s4
  have hg : g * ((1 - k) * (1 - k1)) = (1 + k) ^ 2 * (1 + k1) ^ 2 * x := by
    linear_combination ((1 - k) * (1 - k1)) * r8
      + (x * (1 + k1) ^ 2 * (1 + k) ^ 2 * im1 * (1 - k1)) * r2 + (x * (1 + k1) ^ 2 * (1 + k) ^ 2) * r4
  have hs6 : -4 * g * (1 + k1 - k1 ^ 2) * (1 + k - k ^ 2)
      = (1 - g) * (1 - 4 * k1 - k1 ^ 2) * (1 - 4 * k - k ^ 2) := by linear_combination s6
  have huW : IsUnit (ρ W) := by
    have hu := az_unit p hp hp5 hρp (ρ k) (ρ k1) (ρ x) (ρ Z) (ρ X1) (ρ Xk) (ρ g) (ρ im) (ρ im1)
      (ρ ix) (ρ iL) (ρ iL1) (ρ tt)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ s2)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ r2)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ r4)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hiL)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hiL1)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ R7)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ R13)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hg)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat, map_zero]
        using congrArg ρ r9)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ ht)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hs6)
      heul
    rw [hW]
    simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat] using hu
  obtain ⟨vb, hvb⟩ := huW.exists_right_inv
  obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective vb
  have hV' : ρ V = vb := by rw [hρ]; exact hV
  obtain ⟨c, hc⟩ := hker (W * V - 1) (by rw [map_sub, map_mul, map_one, hV', hvb, sub_self])
  obtain ⟨mxx, hmxx⟩ := hμ x
  have hmx : mfr σ p beta x = 0 := by
    linear_combination (-(mfr σ p beta x)) * hc + V * hWm - (((p : ℕ) : A) * c) * hmxx
      - (c * mxx) * hpp
  have hm1 : mfr σ p beta X1 = 0 := by
    rw [hmx, mul_zero] at Tk
    apply unit_pow_cancel (1 - k) im _ (by linear_combination r2) (p - 1)
    apply unit_pow_cancel x ix _ s2 p
    apply unit_pow_cancel (1 - 4 * k - k ^ 2) iL _ (by linear_combination hiL) p
    linear_combination -Tk
  have hmk : mfr σ p beta Xk = 0 := by
    rw [hm1] at R1r
    exact unit_pow_cancel X1 (-Xk) _ (by linear_combination -R13) (3 * p - 1) R1r
  have hmy : mfr σ p beta y = 0 := by
    rw [hmk, mul_zero] at Tkk
    apply unit_pow_cancel (1 - kk) ikm _ (by linear_combination r11) (p - 1)
    apply unit_pow_cancel Xk (-X1) _ (by linear_combination -R13) p
    apply unit_pow_cancel (1 - 4 * kk - kk ^ 2) iLk _ (by linear_combination s5) p
    linear_combination -Tkk
  have a16 : -22 * x * y + (x + y) * (-x * y + 1) = -4 * (x * y + 1) ^ 2 := r16
  have a17 : (-x + y) ^ 2 = 20 * (x * y + 1) ^ 2 := r17
  obtain ⟨e, he⟩ : ∃ e : A, e = 1 + y * x := ⟨_, rfl⟩
  have hee : ei * e = 1 := by rw [he]; linear_combination r15
  have hbh : bh x y = -4 * e ^ 2 := by
    unfold bh; rw [he]; linear_combination a16
  have h4 : (4 : A) * (25 * tt ^ 2) = 1 := by linear_combination (10 * tt + 1) * ht
  have hch : ch x y = -e ^ 4 := by
    have h4ch : 4 * ch x y = -4 * e ^ 4 := by
      have hid : 4 * ch x y = bh x y ^ 2 - (y - x) ^ 2 * e ^ 2 := by
        unfold bh ch phi; rw [he]; ring
      rw [hid, hbh]
      linear_combination (-(e ^ 2)) * a17 + (20 * e ^ 2 * (e + 1 + x * y)) * he
    linear_combination (25 * tt ^ 2) * h4ch - (ch x y + e ^ 4) * h4
  have hNN : eval x (NN beta (X : A[X]) (C y) p) = e ^ (2 * (p - 1)) * ((S p : ℤ) : A) := by
    have h := NN_map (evalRingHom x) beta (X : A[X]) (C y) p
    simp only [coe_evalRingHom, eval_X, eval_C] at h
    rw [h]
    unfold NN S
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hee' : ee x y = e := by unfold ee; rw [he]
    rw [hbh, hch, hee', Tc_at e ei hee n, show 2 * (p - 1) = 2 * n + 2 * (p - 1 - n) by omega, pow_add]
    push_cast
    ring
  rw [he] at hNN
  exact satz3 p hp hp5 hpp hann beta hu0 hu1 hur hup1z σ x y ei δx δy _
    (by linear_combination r15) hσx hσy hmx hmy hNN
end OMA.H4
end
section
namespace OMA.H4
open Polynomial OMA.S_oeis_a329478
set_option maxHeartbeats 4000000 in
lemma b12t2_fix4 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1)
    {A : Type*} [CommRing A] (k t : A) (σ : A →+* A) (hk8 : P8 k = 0) (ht : 10 * t = 1)
    (hpp : ((p : ℕ) : A) ^ 2 = 0) (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) :
    mfr σ p beta (e_px k t) = 0 ∧ mfr σ p beta (Xi2 k (e_im k t)) = 0
      ∧ mfr σ p beta (Xi (e_ka k t) (e_ikp k t)) = 0 ∧ mfr σ p beta (e_py k t) = 0 := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hu0 := beta_zero
  have hu1 := beta_one
  have hur := beta_rec
  have hup := beta_prime p hp
  have hu2p := beta_two_prime p hp
  have hup1z := beta_pred_prime_sq p hp hp2
  have hδ : ∀ a : A, ∃ δ : A, σ a = a ^ p - ((p : ℕ) : A) * δ := by
    intro a
    obtain ⟨b, hb⟩ := hσ a
    exact ⟨-b, by rw [hb]; ring⟩
  have hμ : ∀ a : A, ∃ m : A, mfr σ p beta a = ((p : ℕ) : A) * m := by
    intro a
    obtain ⟨b, hb⟩ := hσ a
    exact ⟨a ^ p * Te p beta a - Fe beta p a * b, by unfold mfr; rw [hb]; ring⟩
  have r1 := cm_r1 k t hk8 ht
  have r2 := cm_r2 k t hk8 ht
  have r3 := cm_r3 k t hk8 ht
  have r4 := cm_r4 k t hk8 ht
  have r5 := cm_r5 k t hk8 ht
  have r6 := cm_r6 k t hk8 ht
  have r7 := cm_r7 k t hk8 ht
  have r8 := cm_r8 k t hk8 ht
  have r9 := cm_r9 k t hk8 ht
  have r10 := cm_r10 k t hk8 ht
  have r11 := cm_r11 k t hk8 ht
  have r12 := cm_r12 k t hk8 ht
  have r13 := cm_r13 k t hk8 ht
  have r15 := cm_r15 k t hk8 ht
  have r16 := cm_r16 k t hk8 ht
  have r17 := cm_r17 k t hk8 ht
  have s2 := cm_s2 k t hk8 ht
  have s3 := cm_s3 k t hk8 ht
  have s4 := cm_s4 k t hk8 ht
  have s5 := cm_s5 k t hk8 ht
  have s6 := cm_s6 k t hk8 ht
  generalize e_ip k t = ip at r1 r5
  generalize e_im k t = im at r2 r6 r8 r13 ⊢
  generalize e_kp k t = k1 at r3 r4 r6 r7 r8 s4 s6
  generalize e_ipp k t = ip1 at r3 r6
  generalize e_imp k t = im1 at r4 r7 r8
  generalize e_px k t = x at r5 r7 r8 r15 r16 r17 s2 ⊢
  generalize e_gam k t = g at r8 r9 s6
  generalize e_py k t = y at r12 r15 r16 r17 ⊢
  generalize e_ka k t = kk at r10 r11 r12 r13 s5 ⊢
  generalize e_ikp k t = ikp at r10 r13 ⊢
  generalize e_ikm k t = ikm at r11 r12
  generalize e_ei k t = ei at r15
  generalize f_ix k t = ix at s2
  generalize f_iL k t = iL at s3
  generalize f_iL1 k t = iL1 at s4
  generalize f_iLk k t = iLk at s5
  have R1 : ip * (1 + k) = 1 := by linear_combination r1
  have R3 : ip1 * (1 + k1) = 1 := by linear_combination r3
  have R5 : Xi k ip = x := by unfold Xi; linear_combination -r5
  have R6 : Xi k1 ip1 = Xi2 k im := by unfold Xi Xi2; linear_combination r6
  have R7 : x * Xi2 k1 im1 = -1 := by unfold Xi2; linear_combination r7
  have R10 : ikp * (1 + kk) = 1 := by linear_combination r10
  have R12 : Xi2 kk ikm = y := by unfold Xi2; linear_combination -r12
  have R13 : Xi2 k im * Xi kk ikp = -1 := by unfold Xi Xi2; linear_combination r13
  obtain ⟨δk, hσk⟩ := hδ k
  obtain ⟨δk1, hσk1⟩ := hδ k1
  obtain ⟨δkk, hσkk⟩ := hδ kk
  obtain ⟨δx, hσx⟩ := hδ x
  obtain ⟨δy, hσy⟩ := hδ y
  obtain ⟨δ1, hσ1⟩ := hδ (Xi2 k im)
  have Tk := transport p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ k ip im δk R1 r2 hσk
  have Tk1 := transport p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ k1 ip1 im1 δk1 R3 r4 hσk1
  have Tkk := transport p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ kk ikp ikm δkk R10 r11 hσkk
  have Rx := mfr_reflect p hp hp5 hpp beta hu0 hu1 hur hup1z σ x (Xi2 k1 im1) δx R7 hσx
  have R1r := mfr_reflect p hp hp5 hpp beta hu0 hu1 hur hup1z σ (Xi2 k im) (Xi kk ikp) δ1 R13 hσ1
  rw [R5] at Tk
  rw [R6] at Tk1
  rw [R12] at Tkk
  generalize Xi2 k im = X1 at Tk Tk1 R1r R13 ⊢
  generalize Xi2 k1 im1 = Z at Tk1 Rx R7
  generalize Xi kk ikp = Xk at Tkk R1r R13 ⊢
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hρp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hρ, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.subset_span rfl
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have heul : (-15 : A ⧸ I) ^ (p / 2) = 1 := by
    obtain ⟨c, hc⟩ := dvd_of_zmod p ((-15) ^ (p / 2) - 1) (by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_one, ← legendreSym.eq_pow,
        jacobiSym.legendreSym.to_jacobiSym, hj, Int.cast_one, sub_self])
    have h : (((-15) ^ (p / 2) - 1 : ℤ) : A ⧸ I) = 0 := by
      rw [hc]; push_cast; rw [hρp, zero_mul]
    push_cast at h
    linear_combination h
  obtain ⟨W, hW⟩ : ∃ W : A, W = (1 - 4 * k1 - k1 ^ 2) ^ p * X1 ^ p * (1 - k1) ^ (p - 1)
        * (1 - 4 * k - k ^ 2) ^ p * x ^ p * (1 - k) ^ (p - 1)
      - 4 * (1 + k1 - k1 ^ 2) ^ p * Z ^ p * (1 + k1) ^ (2 * (p - 1)) * x ^ (3 * p - 1)
        * (1 + k - k ^ 2) ^ p * X1 ^ p * (1 + k) ^ (2 * (p - 1)) := ⟨_, rfl⟩
  have hWm : W * mfr σ p beta x = 0 := by
    rw [hW]
    generalize mfr σ p beta x = mx at Tk Rx ⊢
    generalize mfr σ p beta X1 = m1 at Tk Tk1
    generalize mfr σ p beta Z = mz at Tk1 Rx
    generalize (1 - 4 * k1 - k1 ^ 2) ^ p = L1p at Tk1 ⊢
    generalize X1 ^ p = X1p at Tk Tk1 ⊢
    generalize (1 - k1) ^ (p - 1) = A1 at Tk1 ⊢
    generalize (1 - 4 * k - k ^ 2) ^ p = Lp0 at Tk ⊢
    generalize x ^ p = xp at Tk ⊢
    generalize (1 - k) ^ (p - 1) = A0 at Tk ⊢
    generalize (1 + k1 - k1 ^ 2) ^ p = M1p at Tk1 ⊢
    generalize Z ^ p = Zp at Tk1 ⊢
    generalize (1 + k1) ^ (2 * (p - 1)) = B1 at Tk1 ⊢
    generalize x ^ (3 * p - 1) = x3 at Rx ⊢
    generalize (1 + k - k ^ 2) ^ p = Mp0 at Tk ⊢
    generalize (1 + k) ^ (2 * (p - 1)) = B0 at Tk ⊢
    linear_combination (-(Lp0 * xp * A0 * (L1p * X1p * A1))) * Rx
      + (-(2 * x3 * (M1p * Zp * B1))) * Tk + (-(x3 * (Lp0 * xp * A0))) * Tk1
  have hiL : iL * (1 - 4 * k - k ^ 2) = 1 := by linear_combination s3
  have hiL1 : iL1 * (1 - 4 * k1 - k1 ^ 2) = 1 := by linear_combination s4
  have hg : g * ((1 - k) * (1 - k1)) = (1 + k) ^ 2 * (1 + k1) ^ 2 * x := by
    linear_combination ((1 - k) * (1 - k1)) * r8
      + (x * (1 + k1) ^ 2 * (1 + k) ^ 2 * im1 * (1 - k1)) * r2 + (x * (1 + k1) ^ 2 * (1 + k) ^ 2) * r4
  have hs6 : -4 * g * (1 + k1 - k1 ^ 2) * (1 + k - k ^ 2)
      = (1 - g) * (1 - 4 * k1 - k1 ^ 2) * (1 - 4 * k - k ^ 2) := by linear_combination s6
  have huW : IsUnit (ρ W) := by
    have hu := az_unit p hp hp5 hρp (ρ k) (ρ k1) (ρ x) (ρ Z) (ρ X1) (ρ Xk) (ρ g) (ρ im) (ρ im1)
      (ρ ix) (ρ iL) (ρ iL1) (ρ t)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ s2)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ r2)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ r4)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hiL)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hiL1)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ R7)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ R13)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hg)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat, map_zero]
        using congrArg ρ r9)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ ht)
      (by simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat]
        using congrArg ρ hs6)
      heul
    rw [hW]
    simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg, map_ofNat] using hu
  obtain ⟨vb, hvb⟩ := huW.exists_right_inv
  obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective vb
  have hV' : ρ V = vb := by rw [hρ]; exact hV
  obtain ⟨c, hc⟩ := hker (W * V - 1) (by rw [map_sub, map_mul, map_one, hV', hvb, sub_self])
  obtain ⟨mxx, hmxx⟩ := hμ x
  have hmx : mfr σ p beta x = 0 := by
    linear_combination (-(mfr σ p beta x)) * hc + V * hWm - (((p : ℕ) : A) * c) * hmxx
      - (c * mxx) * hpp
  have hm1 : mfr σ p beta X1 = 0 := by
    rw [hmx, mul_zero] at Tk
    apply unit_pow_cancel (1 - k) im _ (by linear_combination r2) (p - 1)
    apply unit_pow_cancel x ix _ s2 p
    apply unit_pow_cancel (1 - 4 * k - k ^ 2) iL _ (by linear_combination hiL) p
    linear_combination -Tk
  have hmk : mfr σ p beta Xk = 0 := by
    rw [hm1] at R1r
    exact unit_pow_cancel X1 (-Xk) _ (by linear_combination -R13) (3 * p - 1) R1r
  have hmy : mfr σ p beta y = 0 := by
    rw [hmk, mul_zero] at Tkk
    apply unit_pow_cancel (1 - kk) ikm _ (by linear_combination r11) (p - 1)
    apply unit_pow_cancel Xk (-X1) _ (by linear_combination -R13) p
    apply unit_pow_cancel (1 - 4 * kk - kk ^ 2) iLk _ (by linear_combination s5) p
    linear_combination -Tkk
  exact ⟨hmx, hm1, hmk, hmy⟩
theorem b12t2_fix_reflect {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1z : ((u (p - 1) : ℤ) : ZMod (p ^ 2)) = 1)
    (σ : A →+* A) (z w δ : A) (hz : z * w = -1) (hσ : σ z = z ^ p - ((p : ℕ) : A) * δ)
    (hm : mfr σ p u z = 0) :
    Fe u p w * σ z = z * Fe u p z := by
  have hp2 : p ≠ 2 := by omega
  have hr := Fe_reflect_sq (B := A) p hp hp2 hpp u hu0 hu1 hur hup1z z w hz
  unfold mfr at hm
  have rz : z * z ^ (p - 1) = z ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
  have h2p : z ^ (2 * p - 1) = z ^ p * z ^ (p - 1) := by rw [← pow_add]; congr 1; omega
  rw [← sub_eq_zero]
  apply unit_pow_cancel z (-w) _ (by linear_combination -hz) (2 * p - 1)
  rw [h2p]
  linear_combination (z ^ p * σ z) * hr - (z ^ p * Fe u p z) * rz - σ z * hm
    + (Fe u p z * (z ^ p - σ z + ((p : ℕ) : A) * δ)) * hσ - (Fe u p z * δ ^ 2) * hpp
theorem b12t2_fixpoint (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1)
    (A : Type*) [CommRing A] (k t x y : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hy : y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) :
    Fe beta p x * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * Te p beta x = 0
      ∧ Fe beta p y * (y ^ p - σ y) + ((p : ℕ) : A) * y ^ p * Te p beta y = 0 := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨h1, -, -, h4⟩ := b12t2_fix4 p hp hp5 hj k t σ hk8 ht hpp hσ
  have ex : x = e_px k t := hx
  have ey : y = e_py k t := hy
  rw [ex, ey]
  unfold mfr at h1 h4
  exact ⟨h1, h4⟩
set_option maxHeartbeats 4000000 in
theorem b12t2_chain (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1)
    (A : Type*) [CommRing A] (k t x y : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hy : y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) :
    Fe beta p y * (t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) = Fe beta p x * σ (t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨hmx, hm1, hmk, hmy⟩ := b12t2_fix4 p hp hp5 hj k t σ hk8 ht hpp hσ
  have hu0 := beta_zero
  have hu1 := beta_one
  have hur := beta_rec
  have hup := beta_prime p hp
  have hu2p := beta_two_prime p hp
  have hup1z := beta_pred_prime_sq p hp hp2
  have hδ : ∀ a : A, ∃ δ : A, σ a = a ^ p - ((p : ℕ) : A) * δ := by
    intro a
    obtain ⟨b, hb⟩ := hσ a
    exact ⟨-b, by rw [hb]; ring⟩
  have ex : x = e_px k t := hx
  have ey : y = e_py k t := hy
  have hOm : t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7) = Mu (e_ka k t) (e_ikm k t) * Mu k (e_im k t) * (-(Xi (e_ka k t) (e_ikp k t))) := by
    rw [← b12t2_Om_eq k t hk8 ht]; ring
  rw [ex, ey, hOm]
  have R1 : e_ip k t * (1 + k) = 1 := by linear_combination cm_r1 k t hk8 ht
  have r2 := cm_r2 k t hk8 ht
  have hiL : f_iL k t * (1 - 4 * k - k ^ 2) = 1 := by linear_combination cm_s3 k t hk8 ht
  have R5 : Xi k (e_ip k t) = e_px k t := by unfold Xi; linear_combination -(cm_r5 k t hk8 ht)
  have R10 : e_ikp k t * (1 + e_ka k t) = 1 := by linear_combination cm_r10 k t hk8 ht
  have r11 := cm_r11 k t hk8 ht
  have hiLk : f_iLk k t * (1 - 4 * e_ka k t - e_ka k t ^ 2) = 1 := by
    linear_combination cm_s5 k t hk8 ht
  have R12 : Xi2 (e_ka k t) (e_ikm k t) = e_py k t := by
    unfold Xi2; linear_combination -(cm_r12 k t hk8 ht)
  have R13 : Xi2 k (e_im k t) * Xi (e_ka k t) (e_ikp k t) = -1 := by
    unfold Xi Xi2; linear_combination cm_r13 k t hk8 ht
  obtain ⟨δk, hσk⟩ := hδ k
  obtain ⟨δa, hσa⟩ := hδ (e_ka k t)
  obtain ⟨δ1, hσ1⟩ := hδ (Xi2 k (e_im k t))
  have Fa := b12t2_fix_mu p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ k (e_ip k t) (e_im k t)
    (f_iL k t) δk R1 r2 hiL hσk (by rw [R5]; exact hmx)
  rw [R5] at Fa
  have Fb := b12t2_fix_reflect p hp hp5 hpp beta hu0 hu1 hur hup1z σ (Xi2 k (e_im k t))
    (Xi (e_ka k t) (e_ikp k t)) δ1 R13 hσ1 hm1
  have Fc := b12t2_fix_mu p hp hp5 hpp beta hu0 hu1 hur hup hu2p hup1z σ (e_ka k t) (e_ikp k t)
    (e_ikm k t) (f_iLk k t) δa R10 r11 hiLk hσa hmk
  rw [R12] at Fc
  have hσR : σ (Xi2 k (e_im k t)) * σ (Xi (e_ka k t) (e_ikp k t)) = -1 := by
    rw [← map_mul, R13, map_neg, map_one]
  rw [map_mul, map_mul, map_neg]
  linear_combination (-(Mu k (e_im k t) * Xi (e_ka k t) (e_ikp k t))) * Fc
    + (-(σ (Mu (e_ka k t) (e_ikm k t)) * Mu k (e_im k t) * Xi (e_ka k t) (e_ikp k t)
      * Fe beta p (Xi (e_ka k t) (e_ikp k t)))) * hσR
    + (σ (Mu (e_ka k t) (e_ikm k t)) * Mu k (e_im k t) * Xi (e_ka k t) (e_ikp k t)
      * σ (Xi (e_ka k t) (e_ikp k t))) * Fb
    + (σ (Mu (e_ka k t) (e_ikm k t)) * Mu k (e_im k t) * σ (Xi (e_ka k t) (e_ikp k t))
      * Fe beta p (Xi2 k (e_im k t))) * R13
    + (-(σ (Mu (e_ka k t) (e_ikm k t)) * σ (Xi (e_ka k t) (e_ikp k t)))) * Fa
end OMA.H4
end
section
namespace OMA.H4
open Polynomial OMA.S_oeis_a329478
lemma b12t2_three_inv (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) {A : Type*} [CommRing A]
    (hpp : ((p : ℕ) : A) ^ 2 = 0) : ∃ i3 : A, 3 * i3 = 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h1 : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> rw [h]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p ^ 2 = 3 * m + 1 := ⟨p ^ 2 / 3, by have := Nat.div_add_mod (p ^ 2) 3; omega⟩
  refine ⟨-((m : ℕ) : A), ?_⟩
  have h := congrArg (fun n : ℕ => (n : A)) hm
  push_cast at h
  linear_combination h - hpp
lemma b12t2_root_uniq {A : Type*} [CommRing A] (P r r' d Ri : A) (hpp : P ^ 2 = 0)
    (hr : afP r = 0) (hr' : afP r' = 0) (hd : r = r' + P * d) (hR : 6000 * Ri = 1) : r = r' := by
  have hT := afTaylor r' (-(P * d))
  rw [show r' - -(P * d) = r by rw [hd]; ring, hr, hr'] at hT
  have h1 : P * d * afdP r' = 0 := by
    linear_combination (-1 : A) * hT - d ^ 2 * afQ r' (-(P * d)) * hpp
  have h2 : P * d = 0 := by
    linear_combination (Ri * P * d * afU r') * hr' + (Ri * afV r') * h1 - (P * d) * hR
      - (Ri * P * d) * afBez r'
  linear_combination hd + h2
set_option maxHeartbeats 2000000 in
lemma b12t2_frob (p : ℕ) (hp : p.Prime) {A : Type*} [CommRing A] (k t z : A) (hk8 : P8 k = 0)
    (ht : 10 * t = 1) (hz : z = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7)) :
    ∃ c : A, k ^ p = z ^ (2 * (p % 15)) + z ^ (4 * (p % 15)) + z ^ (5 * (p % 15)) + z ^ (7 * (p % 15))
      + ((p : ℕ) : A) * c := by
  obtain ⟨h15, hg, -⟩ := b12t2_zeta k t z hk8 ht hz
  have hpow : ∀ a : ℕ, (z ^ a) ^ p = z ^ (a * (p % 15)) := by
    intro a
    rw [← pow_mul, show a * p = 15 * (a * (p / 15)) + a * (p % 15) by
      have := Nat.div_add_mod p 15
      calc a * p = a * (15 * (p / 15) + p % 15) := by rw [this]
        _ = _ := by ring, pow_add, pow_mul, h15, one_pow, one_mul]
  have hfr : ∀ a b c d : A, ∃ e : A, (a + b + c + d) ^ p = a ^ p + b ^ p + c ^ p + d ^ p
      + ((p : ℕ) : A) * e := by
    intro a b c d
    have hpQ := quot_p_zero (A := A) p
    have h : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) ((a + b + c + d) ^ p
        - (a ^ p + b ^ p + c ^ p + d ^ p)) = 0 := by
      simp only [map_sub, map_add, map_pow]
      rw [add_pow_p p hp hpQ, add_pow_p p hp hpQ, add_pow_p p hp hpQ, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨e, he⟩ := h
    exact ⟨e, by linear_combination -he⟩
  obtain ⟨e, he⟩ := hfr (z ^ 2) (z ^ 4) (z ^ 5) (z ^ 7)
  refine ⟨e, ?_⟩
  rw [← hg, he, hpow, hpow, hpow, hpow]
lemma b12t2_sigma_root (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) {A : Type*} [CommRing A] (k t τ : A)
    (σ : A →+* A) (ht : 10 * t = 1) (hpp : ((p : ℕ) : A) ^ 2 = 0) (hk8 : P8 k = 0) (hτ : afP τ = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b)
    (hc : ∃ c : A, k ^ p = τ + ((p : ℕ) : A) * c) : σ k = τ := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨b, hb⟩ := hσ k
  obtain ⟨i3, hi3⟩ := b12t2_three_inv p hp hp5 hpp
  have hk' : afP k = 0 := by unfold afP; unfold P8 at hk8; exact hk8
  have hσk : afP (σ k) = 0 := by rw [← afP_map, hk', map_zero]
  apply b12t2_root_uniq ((p : ℕ) : A) (σ k) τ (b + c) (i3 * 5 * t * t ^ 3) hpp hσk hτ
  · rw [hb, hc]; ring
  · linear_combination (2000 * 5 * t * t ^ 3) * hi3 + (1 + 10 * t + 100 * t ^ 2 + 1000 * t ^ 3) * ht
theorem b12t2_sigma_k_1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (A : Type*) [CommRing A] (k t : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 1) : σ k = k := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨z, hz⟩ : ∃ z : A, z = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7) := ⟨_, rfl⟩
  obtain ⟨-, hg, -⟩ := b12t2_zeta k t z hk8 ht hz
  apply b12t2_sigma_root p hp hp5 k t k σ ht hpp hk8 (by unfold afP; unfold P8 at hk8; exact hk8) hσ
  obtain ⟨c, hc⟩ := b12t2_frob p hp k t z hk8 ht hz
  rw [h15] at hc
  exact ⟨c, by rw [hc, ← hg] <;> ring⟩
theorem b12t2_sigma_k_4 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (A : Type*) [CommRing A] (k t : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 4) : k * σ k = -1 := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨z, hz⟩ : ∃ z : A, z = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7) := ⟨_, rfl⟩
  obtain ⟨h1, -, h4, -⟩ := b12t2_zeta k t z hk8 ht hz
  have hτ : afP (z + z ^ 5 + z ^ 8 + z ^ 13) = 0 := by
    unfold afP; unfold P8 at hk8
    generalize z + z ^ 5 + z ^ 8 + z ^ 13 = s at h4 ⊢
    linear_combination s ^ 8 * hk8 + (-k ^ 7 * s ^ 7 - k ^ 6 * s ^ 7 + k ^ 6 * s ^ 6 - 7 * k ^ 5 * s ^ 7 + k ^ 5 * s ^ 6 - k ^ 5 * s ^ 5 + 7 * k ^ 4 * s ^ 7 + 7 * k ^ 4 * s ^ 6 - k ^ 4 * s ^ 5 + k ^ 4 * s ^ 4 - 7 * k ^ 3 * s ^ 6 - 7 * k ^ 3 * s ^ 5 + k ^ 3 * s ^ 4 - k ^ 3 * s ^ 3 - 7 * k ^ 2 * s ^ 7 + 7 * k ^ 2 * s ^ 5 + 7 * k ^ 2 * s ^ 4 - k ^ 2 * s ^ 3 + k ^ 2 * s ^ 2 - 7 * k * s ^ 7 + 7 * k * s ^ 6 - 7 * k * s ^ 4 - 7 * k * s ^ 3 + k * s ^ 2 - k * s + s ^ 7 + 7 * s ^ 6 - 7 * s ^ 5 + 7 * s ^ 3 + 7 * s ^ 2 - s + 1) * h4
  have hσk := b12t2_sigma_root p hp hp5 k t (z + z ^ 5 + z ^ 8 + z ^ 13) σ ht hpp hk8 hτ hσ (by
    obtain ⟨c, hc⟩ := b12t2_frob p hp k t z hk8 ht hz
    rw [h15] at hc
    exact ⟨c, by rw [hc]; linear_combination (z + z ^ 5 + z ^ 13) * h1⟩)
  rw [hσk]
  exact h4
lemma b12t2_sigma_t {A : Type*} [CommRing A] (σ : A →+* A) (t : A) (ht : 10 * t = 1) : σ t = t := by
  have h2 : 10 * σ t = 1 := by
    have h := congrArg σ ht
    simpa only [map_mul, map_ofNat, map_one] using h
  linear_combination (-(σ t)) * ht + t * h2
lemma b12t2_sigma_k_4' (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (A : Type*) [CommRing A] (k t : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 4) : σ k = -f_ik k t := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  have hks := b12t2_sigma_k_4 p hp hp5 A k t σ hk ht hpp hσ h15
  have hik := cm_s1 k t hk8 ht
  linear_combination (-(σ k)) * hik + (f_ik k t) * hks
theorem b12t2_sigma_x_4 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1)
    (A : Type*) [CommRing A] (k t x y : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hy : y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 4) : σ x * x = -1 ∧ σ y * y = -1 := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  have hσk := b12t2_sigma_k_4' p hp hp5 A k t σ hk ht hpp hσ h15
  have hσt := b12t2_sigma_t σ t ht
  constructor
  · rw [hx]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, hσk, hσt]
    linear_combination b12t2_tau4_x k t hk8 ht
  · rw [hy]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, hσk, hσt]
    linear_combination b12t2_tau4_y k t hk8 ht
set_option maxHeartbeats 2000000 in
theorem b12t2_H2_of_sq_1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1)
    (A : Type*) [CommRing A] (k t x y : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hy : y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 1) (Z : ℤ) (hZ : (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A)) :
    (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x) := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  have hσk := b12t2_sigma_k_1 p hp hp5 A k t σ hk ht hpp hσ h15
  have hσt := b12t2_sigma_t σ t ht
  have hch := b12t2_chain p hp hp5 hj A k t x y σ hk ht hx hy hpp hσ
  have hσx : σ x = x := by rw [hx]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, hσk, hσt]
  have hσy : σ y = y := by rw [hy]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, hσk, hσt]
  have hσO : σ (t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) = t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7) := by simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, hσk, hσt]
  rw [hσO] at hch
  have hOi := b12t2_Om_inv k t hk8 ht
  change (1 + y * x) * Fe beta p x * Fe beta p y = _
  change Fe beta p x ^ 2 = _ at hZ
  rw [map_add, map_one, map_mul, hσx, hσy]
  generalize Fe beta p x = Fx at hch hZ ⊢
  generalize Fe beta p y = Fy at hch ⊢
  have hFy : Fy = Fx := by
    linear_combination (t ^ 4 * (-875 - 3500 * k + 7375 * k ^ 2 - 58750 * k ^ 3 + 61250 * k ^ 4
      - 27625 * k ^ 5 + 750 * k ^ 6 - 4125 * k ^ 7)) * hch - (Fy - Fx) * hOi
  linear_combination ((1 + y * x) * Fx) * hFy + (1 + y * x) * hZ
set_option maxHeartbeats 2000000 in
theorem b12t2_H2_of_sq_4 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = 1)
    (A : Type*) [CommRing A] (k t x y : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hy : y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 4) (Z : ℤ)
    (hZ : (x * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n)) ^ 2 = ((Z : ℤ) : A)) :
    (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x) := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  have hσk := b12t2_sigma_k_4' p hp hp5 A k t σ hk ht hpp hσ h15
  have hσt := b12t2_sigma_t σ t ht
  obtain ⟨hσx, hσy⟩ := b12t2_sigma_x_4 p hp hp5 hj A k t x y σ hk ht hx hy hpp hσ h15
  have hch := b12t2_chain p hp hp5 hj A k t x y σ hk ht hx hy hpp hσ
  have hR4 : σ (t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) * y = (t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) * x := by
    rw [hx, hy]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, hσk, hσt]
    linear_combination b12t2_tau4_Om k t hk8 ht
  have hOi := b12t2_Om_inv k t hk8 ht
  have hix : x * f_ix k t = 1 := by rw [hx]; exact cm_s2 k t hk8 ht
  have hiy : y * e_yi k t = 1 := by rw [hy]; exact cm_r14 k t hk8 ht
  change (1 + y * x) * Fe beta p x * Fe beta p y = _
  change (x * Fe beta p x) ^ 2 = _ at hZ
  rw [map_add, map_one, map_mul]
  generalize Fe beta p x = Fx at hch hZ ⊢
  generalize Fe beta p y = Fy at hch ⊢
  generalize σ x = sx at hσx ⊢
  generalize σ y = sy at hσy ⊢
  generalize σ (t * (686 + 2964 * k + 1838 * k ^ 2 - 960 * k ^ 3 - 960 * k ^ 4 + 2058 * k ^ 5 + 412 * k ^ 6 + 274 * k ^ 7)) = sO at hch hR4
  generalize f_ix k t = ix at hix
  generalize e_yi k t = iy at hiy
  have hyF : y * Fy = x * Fx := by
    linear_combination (y * (t ^ 4 * (-875 - 3500 * k + 7375 * k ^ 2 - 58750 * k ^ 3 + 61250 * k ^ 4
      - 27625 * k ^ 5 + 750 * k ^ 6 - 4125 * k ^ 7))) * hch
      + (Fx * (t ^ 4 * (-875 - 3500 * k + 7375 * k ^ 2 - 58750 * k ^ 3 + 61250 * k ^ 4
      - 27625 * k ^ 5 + 750 * k ^ 6 - 4125 * k ^ 7))) * hR4 - (y * Fy - x * Fx) * hOi
  have hxyG : x * y * ((1 + y * x) * Fx * Fy - ((Z : ℤ) : A) * (1 + sy * sx)) = 0 := by
    linear_combination ((1 + y * x) * x * Fx) * hyF + (1 + y * x) * hZ
      + (-(((Z : ℤ) : A) * (sy * y))) * hσx + ((Z : ℤ) : A) * hσy
  linear_combination (ix * iy) * hxyG
    - (((1 + y * x) * Fx * Fy - ((Z : ℤ) : A) * (1 + sy * sx)) * y * iy) * hix
    - ((1 + y * x) * Fx * Fy - ((Z : ℤ) : A) * (1 + sy * sx)) * hiy
theorem b12t2_sigma_k_2 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (A : Type*) [CommRing A] (k t : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 2) : σ k = e_kp k t := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨z, hz⟩ : ∃ z : A, z = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7) := ⟨_, rfl⟩
  obtain ⟨-, -, -, h2, -⟩ := b12t2_zeta k t z hk8 ht hz
  apply b12t2_sigma_root p hp hp5 k t (e_kp k t) σ ht hpp hk8
    (by unfold afP; exact b12t2_P8_kp k t hk8 ht) hσ
  obtain ⟨c, hc⟩ := b12t2_frob p hp k t z hk8 ht hz
  rw [h15] at hc
  exact ⟨c, by rw [hc]; linear_combination h2⟩
theorem b12t2_sigma_k_8 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (A : Type*) [CommRing A] (k t : A) (σ : A →+* A)
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (ht : 10 * t = 1)
    (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hσ : ∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) (h15 : p % 15 = 8) :
    σ k = t ^ 1 * (-5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7) := by
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  obtain ⟨z, hz⟩ : ∃ z : A, z = t ^ 3 * (-75 + 2300 * k + 3175 * k ^ 2 - 650 * k ^ 3 - 2050 * k ^ 4 + 2675 * k ^ 5 + 450 * k ^ 6 + 375 * k ^ 7) := ⟨_, rfl⟩
  obtain ⟨h1, -, -, -, h8⟩ := b12t2_zeta k t z hk8 ht hz
  apply b12t2_sigma_root p hp hp5 k t _ σ ht hpp hk8
    (by unfold afP; exact b12t2_P8_t8 k t hk8 ht) hσ
  obtain ⟨c, hc⟩ := b12t2_frob p hp k t z hk8 ht hz
  rw [h15] at hc
  exact ⟨c, by rw [hc, ← h8]; linear_combination (z + z ^ 2 * (z ^ 15 + 1) + z ^ 10 * (z ^ 15 + 1)
    + z ^ 11 * (z ^ 30 + z ^ 15 + 1)) * h1⟩
end OMA.H4
end
section
namespace OMA.H4
open Polynomial OMA.S_oeis_a329478
theorem b12u_H1_proof : ∀ p : ℕ, p.Prime → 5 < p → jacobiSym (-15) p = 1 → (p % 15 = 1 ∨ p % 15 = 4) →
    ∃ th : ℕ → ℤ, th 0 = 0 ∧ th 1 = 5 ∧ (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) ∧
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * (∑ n ∈ Finset.range p, ((th n : ℤ) : A) * x ^ n) = 0 ∧
      ∀ Z : ℤ, (p % 15 = 1 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A)) →
        (p % 15 = 4 → (x * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n)) ^ 2 = ((Z : ℤ) : A)) →
        (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x) := by
  intro p hp h5 hj h15
  refine ⟨thz p beta, thz_zero p beta, thz_one p beta, fun n hn => thz_rel p hp beta n hn, ?_⟩
  intro A _ k t x y σ hk ht hx hy hpp hσ
  refine ⟨?_, fun Z h1 h4 => ?_⟩
  · have h := (b12t2_fixpoint p hp h5 hj A k t x y σ hk ht hx hy hpp hσ).1
    unfold Fe Te at h
    exact h
  · rcases h15 with h | h
    · exact b12t2_H2_of_sq_1 p hp h5 hj A k t x y σ hk ht hx hy hpp hσ h Z (h1 h)
    · exact b12t2_H2_of_sq_4 p hp h5 hj A k t x y σ hk ht hx hy hpp hσ h Z (h4 h)
end OMA.H4
end
theorem OMA.solution : OMA.R_oeis_a329478_R1_H2_R1_H2_R1.H1 := OMA.H4.b12u_H1_proof
