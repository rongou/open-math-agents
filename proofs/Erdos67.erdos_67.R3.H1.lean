import OMAReductions.R_Erdos67_erdos_67_R3

/-!
# Proof of `Erdos67.erdos_67.R3.H1`

We prove the generalized Borwein–Choi–Coons prime-power partial-sum theorem:
for any `±1` sequence `f` satisfying `(f (p * n)).1 = (f p).1 * (f n).1` for `n ≥ 1` and
`(f (n + p ^ r)).1 = (f n).1` for `n ≥ 1` with `¬ p ∣ n` (where `p ≥ 2` and `r ≥ 1`),
the partial sums `∑ k ∈ Finset.Icc 1 m, (f k).1` are unbounded.
-/

-- Credit: @bigdegenenergy

open scoped Classical BigOperators

namespace Erdos67_R3_H1

private lemma sign_sq_eq_one (x : ({-1, 1} : Finset ℝ)) : x.1 * x.1 = 1 := by
  have hx := x.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h <;> simp [h]

private lemma abs_sign_eq_one (x : ({-1, 1} : Finset ℝ)) : |x.1| = 1 := by
  have hx := x.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h <;> simp [h]

private lemma sign_eq_int (x : ({-1, 1} : Finset ℝ)) : ∃ z : ℤ, x.1 = (z : ℝ) := by
  have hx := x.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h
  · exact ⟨-1, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

private lemma sum_sign_eq_int (f : ℕ → ({-1, 1} : Finset ℝ)) (s : Finset ℕ) :
    ∃ z : ℤ, (∑ k ∈ s, (f k).1) = (z : ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨z, hz⟩
    rcases sign_eq_int (f a) with ⟨w, hw⟩
    refine ⟨w + z, ?_⟩
    rw [Finset.sum_insert ha, hw, hz]
    push_cast
    ring

private lemma abs_ge_one_of_ne_zero_of_eq_int {x : ℝ} (hx : x ≠ 0) (hz : ∃ z : ℤ, x = (z : ℝ)) :
    1 ≤ |x| := by
  rcases hz with ⟨z, rfl⟩
  have hz0 : z ≠ 0 := by
    intro h
    apply hx
    simp [h]
  have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
  have : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast hz1
  simpa using this

private lemma one_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  Nat.mul_pos ha hb

private lemma succ_div_eq_of_dvd {N p : ℕ} (hp : 0 < p) (hdvd : p ∣ N + 1) :
    (N + 1) / p = N / p + 1 := by
  rcases hdvd with ⟨q, hq⟩
  have hq0 : 0 < q := by
    by_contra h
    have : q = 0 := Nat.eq_zero_of_not_pos h
    subst this
    simp at hq
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq0)
  have hN : N = p * q' + (p - 1) := by
    rw [Nat.mul_succ] at hq
    omega
  rw [hq, hN, Nat.mul_div_right _ hp]
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos), add_zero]

private lemma succ_div_eq_of_not_dvd {N p : ℕ} (hndvd : ¬ p ∣ N + 1) :
    (N + 1) / p = N / p := by
  by_cases hp : p = 0
  · subst hp; simp
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  have hmod : (N + 1) % p ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hlt : N % p + 1 < p := by
    have h1 : N % p < p := Nat.mod_lt N hp0
    have h2 : (N + 1) % p = (N % p + 1) % p := by simp [Nat.add_mod]
    by_contra hge
    push Not at hge
    have : N % p + 1 = p := by omega
    rw [this, Nat.mod_self] at h2
    exact hmod h2
  have hdiv : N + 1 = p * (N / p) + (N % p + 1) := by
    have := Nat.div_add_mod N p
    omega
  conv_lhs => rw [hdiv, Nat.mul_add_div hp0, Nat.div_eq_of_lt hlt, add_zero]

private theorem h1_aux (f : ℕ → ({-1, 1} : Finset ℝ)) (p r : ℕ)
    (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hmul : ∀ n : ℕ, 1 ≤ n → (f (p * n)).1 = (f p).1 * (f n).1)
    (hper : ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → (f (n + p ^ r)).1 = (f n).1)
    (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧ C < |∑ k ∈ Finset.Icc 1 m, (f k).1| := by
  let ε : ℝ := (f p).1
  have hε2 : ε * ε = 1 := sign_sq_eq_one (f p)
  have hεabs : |ε| = 1 := abs_sign_eq_one (f p)
  have hp0 : 0 < p := by omega
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.Icc 1 N, (f k).1
  let g : ℕ → ℝ := fun k => if p ∣ k then 0 else (f k).1
  let Sg : ℕ → ℝ := fun N => ∑ k ∈ Finset.Icc 1 N, g k
  have hS_succ : ∀ N : ℕ, S (N + 1) = S N + (f (N + 1)).1 := by
    intro N
    exact Finset.sum_Icc_succ_top (by omega) (fun k => (f k).1)
  have hSg_succ : ∀ N : ℕ, Sg (N + 1) = Sg N + g (N + 1) := by
    intro N
    exact Finset.sum_Icc_succ_top (by omega) g
  have hS_rec : ∀ N : ℕ, S N = Sg N + ε * S (N / p) := by
    intro N
    induction N with
    | zero => simp [S, Sg]
    | succ N ih =>
      rw [hS_succ, hSg_succ, ih]
      by_cases hdvd : p ∣ N + 1
      · have hg0 : g (N + 1) = 0 := if_pos hdvd
        have hdiv : (N + 1) / p = N / p + 1 := succ_div_eq_of_dvd hp0 hdvd
        have hf : (f (N + 1)).1 = ε * (f (N / p + 1)).1 := by
          have hmul_eq : N + 1 = p * (N / p + 1) := by
            rcases hdvd with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left _ hp0] at hdiv
            rw [hq, ← hdiv]
          rw [hmul_eq]
          exact hmul (N / p + 1) (Nat.le_add_left 1 (N / p))
        rw [hg0, hdiv, hS_succ, hf]
        ring
      · have hgf : g (N + 1) = (f (N + 1)).1 := if_neg hdvd
        have hdiv : (N + 1) / p = N / p := succ_div_eq_of_not_dvd hdvd
        rw [hgf, hdiv]
        ring
  have hpr_pos : 0 < p ^ r := Nat.pow_pos hp0
  have hp_dvd_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hg_per : ∀ k : ℕ, 1 ≤ k → g (k + p ^ r) = g k := by
    intro k hk
    by_cases hdvd : p ∣ k
    · have hdvd2 : p ∣ k + p ^ r := dvd_add hdvd hp_dvd_pr
      simp [g, hdvd, hdvd2]
    · have hndvd2 : ¬ p ∣ k + p ^ r := by
        intro h
        apply hdvd
        exact (Nat.dvd_add_left hp_dvd_pr).mp h
      simp only [g, hndvd2, ↓reduceIte, hdvd]
      exact hper k hk hdvd
  let M : ℝ := Sg (p ^ r)
  have hSg_per : ∀ n : ℕ, Sg (n + p ^ r) = Sg n + M := by
    intro n
    induction n with
    | zero => simp [Sg, M]
    | succ n ih =>
      have h1 : n + 1 + p ^ r = (n + p ^ r) + 1 := by omega
      rw [h1, hSg_succ, hSg_succ, ih, ← h1, hg_per (n + 1) (by omega)]
      ring
  have hSg_mul_add : ∀ k n : ℕ, Sg (n + k * p ^ r) = Sg n + (k : ℝ) * M := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have h1 : n + (k + 1) * p ^ r = (n + k * p ^ r) + p ^ r := by ring
      rw [h1, hSg_per, ih]
      push_cast
      ring
  have hSg_mul : ∀ k : ℕ, Sg (k * p ^ r) = (k : ℝ) * M := by
    intro k
    have := hSg_mul_add k 0
    simpa [Sg] using this
  have hM_int : ∃ z : ℤ, M = (z : ℝ) := by
    have hEq : M = ∑ k ∈ (Finset.Icc 1 (p ^ r)).filter (fun k => ¬ p ∣ k), (f k).1 := by
      simp only [M, Sg, g]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    rw [hEq]
    exact sum_sign_eq_int f _
  by_cases hM : M ≠ 0
  · -- Case 1: M ≠ 0
    have hM1 : 1 ≤ |M| := abs_ge_one_of_ne_zero_of_eq_int hM hM_int
    obtain ⟨k, hkgt⟩ := exists_nat_gt (2 * C)
    have hk1 : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero] at hkgt
      linarith
    have hpr_eq : p ^ r = p * p ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiv : (k * p ^ r) / p = k * p ^ (r - 1) := by
      rw [hpr_eq]
      have : k * (p * p ^ (r - 1)) = p * (k * p ^ (r - 1)) := by ring
      rw [this, Nat.mul_div_right _ hp0]
    have hdiff : S (k * p ^ r) - ε * S (k * p ^ (r - 1)) = (k : ℝ) * M := by
      have hrec := hS_rec (k * p ^ r)
      rw [hdiv, hSg_mul] at hrec
      linarith
    have hbound : 2 * C < |S (k * p ^ r)| + |S (k * p ^ (r - 1))| := by
      have h1 : (k : ℝ) * 1 ≤ (k : ℝ) * |M| :=
        mul_le_mul_of_nonneg_left hM1 (Nat.cast_nonneg k)
      have h2 : (k : ℝ) * |M| = |S (k * p ^ r) - ε * S (k * p ^ (r - 1))| := by
        rw [hdiff, abs_mul, Nat.abs_cast]
      have h3 : |S (k * p ^ r) - ε * S (k * p ^ (r - 1))| ≤
          |S (k * p ^ r)| + |ε * S (k * p ^ (r - 1))| := abs_sub _ _
      have h4 : |ε * S (k * p ^ (r - 1))| = |S (k * p ^ (r - 1))| := by
        rw [abs_mul, hεabs, one_mul]
      linarith
    by_cases hA : C < |S (k * p ^ r)|
    · exact ⟨k * p ^ r, one_le_mul hk1 hpr_pos, hA⟩
    · have hB : C < |S (k * p ^ (r - 1))| := by linarith
      exact ⟨k * p ^ (r - 1), one_le_mul hk1 (Nat.pow_pos hp0), hB⟩
  · -- Case 2: M = 0
    push Not at hM
    have hSg_per0 : ∀ n k : ℕ, Sg (n + k * p ^ r) = Sg n := by
      intro n k
      rw [hSg_mul_add, hM, mul_zero, add_zero]
    have hSg_add_per0 : ∀ k n : ℕ, Sg (k * p ^ r + n) = Sg n := by
      intro k n
      rw [add_comm, hSg_per0]
    have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ S (m * p ^ r) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hS_zero : ∀ m : ℕ, S (m * p ^ r) = 0 := by
        intro m
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [S]
        · exact hnone m (Nat.pos_of_ne_zero hm0)
      have hdown : ∀ d : ℕ, d ≤ r → ∀ m : ℕ,
          S ((m + p ^ d) * p ^ (r - d)) = S (m * p ^ (r - d)) := by
        intro d
        induction d with
        | zero =>
          intro _ m
          simp only [pow_zero, Nat.sub_zero]
          rw [hS_zero (m + 1), hS_zero m]
        | succ d ih =>
          intro hd m
          have hd' : d ≤ r := by omega
          have ih' := ih hd'
          have hstep : ∀ t x : ℕ,
              S ((x + t * p ^ d) * p ^ (r - d)) = S (x * p ^ (r - d)) := by
            intro t
            induction t with
            | zero => intro x; simp
            | succ t iht =>
              intro x
              have h1 : x + (t + 1) * p ^ d = (x + t * p ^ d) + p ^ d := by ring
              rw [h1, ih', iht]
          have hpow_eq : p ^ (r - d) = p * p ^ (r - (d + 1)) := by
            have : r - d = (r - (d + 1)) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have hLHS_arg : p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1))) =
              (m + p * p ^ d) * p ^ (r - d) := by
            rw [hpow_eq, pow_succ']
            ring
          have hRHS_arg : p * (m * p ^ (r - (d + 1))) = m * p ^ (r - d) := by
            rw [hpow_eq]
            ring
          have hS_eq : S (p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))) =
              S (p * (m * p ^ (r - (d + 1)))) := by
            rw [hLHS_arg, hRHS_arg]
            exact hstep p m
          have hLHS_exp : S (p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))) =
              Sg (p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))) +
              ε * S ((m + p ^ (d + 1)) * p ^ (r - (d + 1))) := by
            rw [hS_rec, Nat.mul_div_right _ hp0]
          have hRHS_exp : S (p * (m * p ^ (r - (d + 1)))) =
              Sg (p * (m * p ^ (r - (d + 1)))) +
              ε * S (m * p ^ (r - (d + 1))) := by
            rw [hS_rec, Nat.mul_div_right _ hp0]
          have hSg_eq : Sg (p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))) =
              Sg (p * (m * p ^ (r - (d + 1)))) := by
            have hpow_sum : p ^ (d + 1) * p ^ (r - (d + 1)) = p ^ r := by
              rw [← pow_add]
              congr 1
              omega
            have hmul_eq : p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1))) =
                p * (m * p ^ (r - (d + 1))) + p * p ^ r := by
              calc
                p * ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))
                    = p * (m * p ^ (r - (d + 1)) + p ^ (d + 1) * p ^ (r - (d + 1))) := by ring
                _ = p * (m * p ^ (r - (d + 1)) + p ^ r) := by rw [hpow_sum]
                _ = p * (m * p ^ (r - (d + 1))) + p * p ^ r := by ring
            rw [hmul_eq, hSg_per0]
          have hε_eq : ε * S ((m + p ^ (d + 1)) * p ^ (r - (d + 1))) =
              ε * S (m * p ^ (r - (d + 1))) := by
            linarith
          calc
            S ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))
                = (ε * ε) * S ((m + p ^ (d + 1)) * p ^ (r - (d + 1))) := by rw [hε2, one_mul]
            _ = ε * (ε * S ((m + p ^ (d + 1)) * p ^ (r - (d + 1)))) := by ring
            _ = ε * (ε * S (m * p ^ (r - (d + 1)))) := by rw [hε_eq]
            _ = (ε * ε) * S (m * p ^ (r - (d + 1))) := by ring
            _ = S (m * p ^ (r - (d + 1))) := by rw [hε2, one_mul]
      have hS_per : ∀ m : ℕ, S (m + p ^ r) = S m := by
        intro m
        have := hdown r (le_refl r) m
        simpa using this
      have hf_per : ∀ n : ℕ, 1 ≤ n → (f (n + p ^ r)).1 = (f n).1 := by
        intro n hn
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have h1 : S (n' + 1 + p ^ r) = S (n' + p ^ r) + (f (n' + 1 + p ^ r)).1 := by
          rw [show n' + 1 + p ^ r = (n' + p ^ r) + 1 by omega]
          exact hS_succ (n' + p ^ r)
        have h2 : S (n' + 1) = S n' + (f (n' + 1)).1 := hS_succ n'
        have h3 : S (n' + 1 + p ^ r) = S (n' + 1) := hS_per (n' + 1)
        have h4 : S (n' + p ^ r) = S n' := hS_per n'
        linarith
      have hf_mul_per : ∀ k n : ℕ, 1 ≤ n → (f (n + k * p ^ r)).1 = (f n).1 := by
        intro k
        induction k with
        | zero => intro n _; simp
        | succ k ih =>
          intro n hn
          have h1 : n + (k + 1) * p ^ r = (n + k * p ^ r) + p ^ r := by ring
          rw [h1, hf_per _ (by omega), ih n hn]
      have hf_pow_mul : ∀ s n : ℕ, 1 ≤ n → (f (p ^ s * n)).1 = ε ^ s * (f n).1 := by
        intro s
        induction s with
        | zero => intro n _; simp
        | succ s ih =>
          intro n hn
          rw [pow_succ', mul_assoc, hmul _ (one_le_mul (Nat.pow_pos hp0) hn), ih n hn]
          ring
      have hf_const : ∀ a : ℕ, 1 ≤ a → (f a).1 = ε ^ r * (f (p ^ r)).1 := by
        intro a ha
        have h1 : (f (a * p ^ r)).1 = (f (p ^ r)).1 := by
          have ha_eq : a * p ^ r = p ^ r + (a - 1) * p ^ r := by
            calc
              a * p ^ r = (1 + (a - 1)) * p ^ r := by congr 1; omega
              _ = p ^ r + (a - 1) * p ^ r := by ring
          rw [ha_eq]
          exact hf_mul_per (a - 1) (p ^ r) hpr_pos
        have h2 : (f (a * p ^ r)).1 = ε ^ r * (f a).1 := by
          rw [mul_comm]
          exact hf_pow_mul r a ha
        have hεr2 : ε ^ r * ε ^ r = 1 := by
          calc
            ε ^ r * ε ^ r = (ε * ε) ^ r := by ring
            _ = 1 ^ r := by rw [hε2]
            _ = 1 := one_pow r
        calc
          (f a).1 = (ε ^ r * ε ^ r) * (f a).1 := by rw [hεr2, one_mul]
          _ = ε ^ r * (ε ^ r * (f a).1) := by ring
          _ = ε ^ r * (f (p ^ r)).1 := by rw [← h2, h1]
      let c : ℝ := ε ^ r * (f (p ^ r)).1
      have hc_abs : |c| = 1 := by
        dsimp [c]
        rw [abs_mul, abs_pow, hεabs, one_pow, one_mul, abs_sign_eq_one]
      have hc_ne : c ≠ 0 := by
        intro h
        rw [h, abs_zero] at hc_abs
        norm_num at hc_abs
      let T : Finset ℕ := (Finset.Icc 1 (p ^ r)).filter (fun k => ¬ p ∣ k)
      have hM_eq : M = (T.card : ℝ) * c := by
        have h1 : M = ∑ k ∈ T, (f k).1 := by
          simp only [M, Sg, g, T]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have h2 : ∑ k ∈ T, (f k).1 = ∑ _k ∈ T, c := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hkIcc : k ∈ Finset.Icc 1 (p ^ r) := (Finset.mem_filter.mp hk).1
          exact hf_const k (Finset.mem_Icc.mp hkIcc).1
        rw [h1, h2, Finset.sum_const, nsmul_eq_mul]
      have h1T : 1 ∈ T := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hpr_pos⟩, ?_⟩
        exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega)
      have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨1, h1T⟩
      have hM_ne : M ≠ 0 := by
        rw [hM_eq]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT_pos)) hc_ne
      exact hM_ne hM
    rcases hm_exists with ⟨m, hm1, hm_ne⟩
    let t : ℕ := r + m
    have hrt : r ≤ t := Nat.le_add_right r m
    have hmt : m < p ^ t := by
      have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp m
      have hpmt : p ^ m ≤ p ^ t := Nat.pow_le_pow_right hp0 (Nat.le_add_left m r)
      omega
    have hmpr_lt : m * p ^ r < p ^ (2 * t) := by
      have hpr_le : p ^ r ≤ p ^ t := Nat.pow_le_pow_right hp0 hrt
      calc
        m * p ^ r < p ^ t * p ^ r := Nat.mul_lt_mul_of_pos_right hmt hpr_pos
        _ ≤ p ^ t * p ^ t := Nat.mul_le_mul_left (p ^ t) hpr_le
        _ = p ^ (2 * t) := by rw [← pow_add, two_mul]
    have hshift : ∀ s A Y : ℕ, p ^ r ∣ A →
        S (p ^ s * A + Y) - ε ^ s * S (A + Y / p ^ s) = S Y - ε ^ s * S (Y / p ^ s) := by
      intro s
      induction s with
      | zero =>
        intro A Y _
        simp
      | succ s ih =>
        intro A Y hA
        have hLHS_arg : p ^ (s + 1) * A + Y = p * (p ^ s * A) + Y := by
          rw [pow_succ']
          ring
        have hLHS_div : (p * (p ^ s * A) + Y) / p = p ^ s * A + Y / p := by
          rw [Nat.mul_add_div hp0]
        have hSg_eq : Sg (p ^ (s + 1) * A + Y) = Sg Y := by
          rcases hA with ⟨q, rfl⟩
          have h1 : p ^ (s + 1) * (p ^ r * q) + Y = (p ^ (s + 1) * q) * p ^ r + Y := by ring
          rw [h1, hSg_add_per0]
        have hS1 : S (p ^ (s + 1) * A + Y) = Sg Y + ε * S (p ^ s * A + Y / p) := by
          rw [hS_rec, hSg_eq, hLHS_arg, hLHS_div]
        have hS2 : S Y = Sg Y + ε * S (Y / p) := hS_rec Y
        have ih' := ih A (Y / p) hA
        have hdiv_pow : (Y / p) / p ^ s = Y / p ^ (s + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        rw [hdiv_pow] at ih'
        calc
          S (p ^ (s + 1) * A + Y) - ε ^ (s + 1) * S (A + Y / p ^ (s + 1))
              = (Sg Y + ε * S (p ^ s * A + Y / p)) - ε * (ε ^ s * S (A + Y / p ^ (s + 1))) := by
                rw [hS1, pow_succ']; ring
          _ = Sg Y + ε * (S (p ^ s * A + Y / p) - ε ^ s * S (A + Y / p ^ (s + 1))) := by ring
          _ = Sg Y + ε * (S (Y / p) - ε ^ s * S (Y / p ^ (s + 1))) := by rw [ih']
          _ = (Sg Y + ε * S (Y / p)) - (ε * ε ^ s) * S (Y / p ^ (s + 1)) := by ring
          _ = S Y - ε ^ (s + 1) * S (Y / p ^ (s + 1)) := by rw [← hS2, ← pow_succ']
    let N : ℕ → ℕ := Nat.rec 0 (fun _ prev => p ^ (2 * t) * prev + m * p ^ r)
    have hN_dvd : ∀ k : ℕ, p ^ r ∣ N k := by
      intro k
      induction k with
      | zero => exact dvd_zero _
      | succ k ih =>
        change p ^ r ∣ p ^ (2 * t) * N k + m * p ^ r
        have hpow_dvd : p ^ r ∣ p ^ (2 * t) := Nat.pow_dvd_pow p (by omega)
        exact dvd_add (dvd_mul_of_dvd_left hpow_dvd _) (dvd_mul_left _ _)
    have hN_pos : ∀ k : ℕ, 1 ≤ k → 1 ≤ N k := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        change 1 ≤ p ^ (2 * t) * N k + m * p ^ r
        have : 1 ≤ m * p ^ r := one_le_mul hm1 hpr_pos
        omega
    have hε2t : ε ^ (2 * t) = 1 := by
      rw [pow_mul, sq, hε2, one_pow]
    have hSN : ∀ k : ℕ, S (N k) = (k : ℝ) * S (m * p ^ r) := by
      intro k
      induction k with
      | zero => simp [N, S]
      | succ k ih =>
        have hstep := hshift (2 * t) (N k) (m * p ^ r) (hN_dvd k)
        have hdiv0 : (m * p ^ r) / p ^ (2 * t) = 0 := Nat.div_eq_of_lt hmpr_lt
        have hS0 : S 0 = 0 := by simp [S]
        rw [hdiv0, add_zero, hε2t, one_mul, hS0, mul_zero, sub_zero] at hstep
        have hNk1 : N (k + 1) = p ^ (2 * t) * N k + m * p ^ r := rfl
        rw [hNk1]
        have : S (N (k + 1)) = S (N k) + S (m * p ^ r) := by
          have : S (p ^ (2 * t) * N k + m * p ^ r) = S (N k) + S (m * p ^ r) := by linarith
          exact this
        rw [this, ih]
        push_cast
        ring
    have hD_int : ∃ z : ℤ, S (m * p ^ r) = (z : ℝ) := sum_sign_eq_int f _
    have hD1 : 1 ≤ |S (m * p ^ r)| := abs_ge_one_of_ne_zero_of_eq_int hm_ne hD_int
    obtain ⟨k, hkgt⟩ := exists_nat_gt C
    have hk1 : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero] at hkgt
      linarith
    refine ⟨N k, hN_pos k hk1, ?_⟩
    change C < |S (N k)|
    rw [hSN k, abs_mul, Nat.abs_cast]
    have h1 : (k : ℝ) * 1 ≤ (k : ℝ) * |S (m * p ^ r)| :=
      mul_le_mul_of_nonneg_left hD1 (Nat.cast_nonneg k)
    linarith

end Erdos67_R3_H1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R3.H1 :=
  Erdos67_R3_H1.h1_aux
