import OMAStatements.S_arxiv_2605_25322
import Mathlib

-- Proposition 4.12 of arXiv:2605.25322. The vertices of the dilated polygon are m p_j + r s_j with
-- 0 ≤ r < m. A coincidence m p_j + r s_j = m p_k + q s_k forces, coordinate by coordinate, either
-- p_j = p_k and r = q, or p_j = p_{k+1} and p_k = p_{j+1}, which is impossible in a polygon of
-- length at least 3. Every straight run of the dilation has at least m ≥ 2 steps, so the middle step
-- of a word a, b, -a with a ⟂ b cannot occur.


open OMA.S_arxiv_2605_25322

theorem q1 (s : ℕ → Fin 3 → ℤ) (i : ℕ) : vertex s (i + 1) = vertex s i + s i := by
  simp [vertex, Finset.sum_range_succ]

theorem q2 (m j : ℕ) (s : ℕ → Fin 3 → ℤ) (hm : 0 < m) : ∀ r, r ≤ m →
    vertex (dilate m s) (m * j + r) = vertex (dilate m s) (m * j) + (r : ℤ) • s j := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [← add_assoc, q1, ih (by omega)]
    have h : (m * j + r) / m = j := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
    simp only [dilate, h]
    push_cast
    rw [add_smul, one_smul, add_assoc]

theorem q3 (m : ℕ) (s : ℕ → Fin 3 → ℤ) (hm : 0 < m) : ∀ j,
    vertex (dilate m s) (m * j) = (m : ℤ) • vertex s j := by
  intro j
  induction j with
  | zero => simp [vertex]
  | succ j ih =>
    rw [Nat.mul_succ, q2 m j s hm m le_rfl, ih, q1, smul_add]

theorem q4 (f g : Fin 3 → ℤ) : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem sc (m x r q σ τ : ℤ) (hr : 0 ≤ r) (hrm : r < m) (hq : 0 ≤ q) (hqm : q < m)
    (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) (hτ : τ = 0 ∨ τ = 1 ∨ τ = -1)
    (h : m * x + r * τ = q * σ) :
    (x = 0 ∧ r * τ = q * σ) ∨ (x = 1 ∧ q * σ - r * τ = m) ∨ (x = -1 ∧ r * τ - q * σ = m) := by
  have h1 : x < 2 := by
    by_contra hx
    have : m * 2 ≤ m * x := by nlinarith
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> nlinarith
  have h2 : -2 < x := by
    by_contra hx
    have : m * x ≤ m * (-2) := by nlinarith
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> nlinarith
  have h3 : x = 0 ∨ x = 1 ∨ x = -1 := by omega
  rcases h3 with rfl | rfl | rfl
  · left; exact ⟨rfl, by linarith⟩
  · right; left; exact ⟨rfl, by linarith⟩
  · right; right; exact ⟨rfl, by linarith⟩

theorem q5 (u : Fin 3 → ℤ) (hu : IsUnitStep u) :
    (u 0 = 1 ∧ u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = -1 ∧ u 1 = 0 ∧ u 2 = 0) ∨
    (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = -1 ∧ u 2 = 0) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1) ∨ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = -1) := by
  obtain ⟨a, rfl | rfl⟩ := hu <;> fin_cases a <;> simp

theorem q6 (m r q x0 x1 x2 u0 u1 u2 v0 v1 v2 : ℤ) (hr : 0 ≤ r) (hrm : r < m) (hq : 0 ≤ q)
    (hqm : q < m)
    (k0 : (x0 = 0 ∧ r * u0 = q * v0) ∨ (x0 = 1 ∧ q * v0 - r * u0 = m) ∨
      (x0 = -1 ∧ r * u0 - q * v0 = m))
    (k1 : (x1 = 0 ∧ r * u1 = q * v1) ∨ (x1 = 1 ∧ q * v1 - r * u1 = m) ∨
      (x1 = -1 ∧ r * u1 - q * v1 = m))
    (k2 : (x2 = 0 ∧ r * u2 = q * v2) ∨ (x2 = 1 ∧ q * v2 - r * u2 = m) ∨
      (x2 = -1 ∧ r * u2 - q * v2 = m))
    (hu : (u0 = 1 ∧ u1 = 0 ∧ u2 = 0) ∨ (u0 = -1 ∧ u1 = 0 ∧ u2 = 0) ∨
      (u0 = 0 ∧ u1 = 1 ∧ u2 = 0) ∨ (u0 = 0 ∧ u1 = -1 ∧ u2 = 0) ∨
      (u0 = 0 ∧ u1 = 0 ∧ u2 = 1) ∨ (u0 = 0 ∧ u1 = 0 ∧ u2 = -1))
    (hv : (v0 = 1 ∧ v1 = 0 ∧ v2 = 0) ∨ (v0 = -1 ∧ v1 = 0 ∧ v2 = 0) ∨
      (v0 = 0 ∧ v1 = 1 ∧ v2 = 0) ∨ (v0 = 0 ∧ v1 = -1 ∧ v2 = 0) ∨
      (v0 = 0 ∧ v1 = 0 ∧ v2 = 1) ∨ (v0 = 0 ∧ v1 = 0 ∧ v2 = -1)) :
    ((x0 = 0 ∧ x1 = 0 ∧ x2 = 0) ∧ r = q) ∨
      ((x0 = v0 ∧ x1 = v1 ∧ x2 = v2) ∧ (x0 = -u0 ∧ x1 = -u1 ∧ x2 = -u2)) := by
  rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp only [mul_zero, mul_one, mul_neg, sub_zero, zero_sub, neg_neg] at k0 k1 k2 <;>
  omega

theorem q7 (m r q : ℤ) (u v d : Fin 3 → ℤ) (hr : 0 ≤ r) (hrm : r < m) (hq : 0 ≤ q)
    (hqm : q < m) (hu : IsUnitStep u) (hv : IsUnitStep v)
    (h : m • d + r • u = q • v) : (d = 0 ∧ r = q) ∨ (d = v ∧ d = -u) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  rw [q4 d 0, q4 d v, q4 d (-u)]
  simp only [Pi.zero_apply, Pi.neg_apply]
  have z14 := q5 u hu
  have z15 := q5 v hv
  have k0 := sc m (d 0) r q (v 0) (u 0) hr hrm hq hqm (by omega) (by omega) h0
  have k1 := sc m (d 1) r q (v 1) (u 1) hr hrm hq hqm (by omega) (by omega) h1
  have k2 := sc m (d 2) r q (v 2) (u 2) hr hrm hq hqm (by omega) (by omega) h2
  exact q6 m r q _ _ _ _ _ _ _ _ _ hr hrm hq hqm k0 k1 k2 z14 z15

theorem q8 (u : Fin 3 → ℤ) (hu : IsUnitStep u) : ∑ c : Fin 3, u c * u c = 1 := by
  rw [Fin.sum_univ_three]
  rcases q5 u hu with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ |
    ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> rw [a0, a1, a2] <;> norm_num

theorem q9 (m : ℕ) (s : ℕ → Fin 3 → ℤ) (hm : 0 < m) (i : ℕ) :
    vertex (dilate m s) i = (m : ℤ) • vertex s (i / m) + ((i % m : ℕ) : ℤ) • s (i / m) := by
  conv_lhs => rw [← Nat.div_add_mod i m]
  rw [q2 m (i / m) s hm (i % m) (Nat.mod_lt i hm).le, q3 m s hm]

theorem q10 : ∀ (n m : ℕ) (s : ℕ → Fin 3 → ℤ), 2 ≤ m → IsPolygon n s →
    IsPolygon (m * n) (dilate m s) ∧ ¬ HasShorteningMove (m * n) (dilate m s) := by
  intro n m s hm ⟨hn, z3, z2, z4⟩
  have z0 : 0 < m := by omega
  have z5 : ∀ i, i < m * n → i / m < n := fun i hi => Nat.div_lt_of_lt_mul hi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i hi
    exact z3 _ (z5 i hi)
  · rw [q3 m s z0, z2, smul_zero]
  · intro i hi i2 z12 z9
    rw [q9 m s z0 i, q9 m s z0 i2] at z9
    have hj := z5 i hi
    have hk := z5 i2 z12
    have e1 := Nat.div_add_mod i m
    have e2 := Nat.div_add_mod i2 m
    have l1 := Nat.mod_lt i z0
    have l2 := Nat.mod_lt i2 z0
    generalize i / m = j at *
    generalize i2 / m = k at *
    generalize i % m = r at *
    generalize i2 % m = q at *
    have hk1 : (m : ℤ) • (vertex s j - vertex s k) + (r : ℤ) • s j = (q : ℤ) • s k := by
      rw [smul_sub]
      linear_combination z9
    rcases q7 m r q (s j) (s k) _ (by omega) (by omega) (by omega) (by omega)
      (z3 j hj) (z3 k hk) hk1 with ⟨hd, hrr⟩ | ⟨hd1, hd2⟩
    · have z13 : j = k := z4 j hj k hk (sub_eq_zero.mp hd)
      have : r = q := by exact_mod_cast hrr
      subst z13; subst this; omega
    · exfalso
      have f1 : vertex s j = vertex s (k + 1) := by
        rw [q1, ← hd1]; abel
      have f2 : vertex s k = vertex s (j + 1) := by
        rw [q1]
        have : s j = -(vertex s j - vertex s k) := by rw [hd2, neg_neg]
        rw [this]; abel
      have z : vertex s 0 = 0 := by simp [vertex]
      have g1 : j = k + 1 ∨ (k + 1 = n ∧ j = 0) := by
        by_cases z1 : k + 1 < n
        · left; exact z4 j hj (k + 1) z1 f1
        · right
          have z10 : k + 1 = n := by omega
          refine ⟨z10, z4 j hj 0 (by omega) ?_⟩
          rw [f1, z10, z2, z]
      have g2 : k = j + 1 ∨ (j + 1 = n ∧ k = 0) := by
        by_cases z1 : j + 1 < n
        · left; exact z4 k hk (j + 1) z1 f2
        · right
          have z6 : j + 1 = n := by omega
          refine ⟨z6, z4 k hk 0 (by omega) ?_⟩
          rw [f2, z6, z2, z]
      omega
  · rintro ⟨i, hi, h1, h2⟩
    simp only [dilate] at h1 h2
    have hj := z5 i hi
    have e1 := Nat.div_add_mod i m
    have l1 := Nat.mod_lt i z0
    have hu := q8 _ (z3 _ hj)
    generalize i / m = j at *
    generalize i % m = r at *
    by_cases hr : r + 1 < m
    · have z8 : m * (j + 1) ≤ m * n := Nat.mul_le_mul_left m (by omega)
      have z1 : i + 1 < m * n := by rw [Nat.mul_succ] at z8; omega
      have hq : (i + 1) / m = j := by
        have : i + 1 = m * j + (r + 1) := by omega
        rw [this, Nat.mul_add_div z0, Nat.div_eq_of_lt hr, add_zero]
      rw [Nat.mod_eq_of_lt z1, hq, hu] at h2
      exact one_ne_zero h2
    · have z11 : ∃ k, (i + 1) % (m * n) / m = k ∧ (i + 2) % (m * n) / m = k := by
        by_cases z6 : j + 1 < n
        · have z8 : m * (j + 2) ≤ m * n := Nat.mul_le_mul_left m (by omega)
          rw [Nat.mul_succ, Nat.mul_succ] at z8
          refine ⟨j + 1, ?_, ?_⟩
          · have z1 : i + 1 < m * n := by omega
            have : i + 1 = m * (j + 1) + 0 := by rw [Nat.mul_succ]; omega
            rw [Nat.mod_eq_of_lt z1, this, Nat.mul_add_div z0, Nat.div_eq_of_lt z0, add_zero]
          · have z1 : i + 2 < m * n := by omega
            have : i + 2 = m * (j + 1) + 1 := by rw [Nat.mul_succ]; omega
            rw [Nat.mod_eq_of_lt z1, this, Nat.mul_add_div z0, Nat.div_eq_of_lt (by omega),
              add_zero]
        · have z7 : n = j + 1 := by omega
          have hN : 1 < m * n := by nlinarith
          refine ⟨0, ?_, ?_⟩
          · have : i + 1 = m * n := by rw [z7, Nat.mul_succ]; omega
            rw [this, Nat.mod_self, Nat.zero_div]
          · have : i + 2 = m * n + 1 := by rw [z7, Nat.mul_succ]; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hN, Nat.div_eq_of_lt (by omega)]
      obtain ⟨k, hk1, hk2⟩ := z11
      rw [hk1] at h2
      rw [hk2] at h1
      rw [h1] at h2
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h2
      rw [hu] at h2
      omega


theorem OMA.solution : type_of% @OMA.S_arxiv_2605_25322.main :=
  q10
