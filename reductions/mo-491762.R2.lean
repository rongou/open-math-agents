import OMAStatements.S_mo_491762

/-!
Reduction `mo-491762.R2` for Zhi-Wei Sun's q-log-convexity conjecture (`mo-491762`).
Splits the interior `3 ≤ m ≤ 4*T - 2` (with `T = n + 1`) at capacity threshold `K = 30`:
- `H1`: analytic interior (`m * (4 * T - m) ≥ 480 * T` and `T < 25 * min m (4 * T - m)^2`)
- `H2`: uniform forward and reverse edge bands (`T ≥ edgeCutoff`)
- `H3`: finite forward band (`3 ≤ m ≤ 239`, `m ≤ 2 * T`, `m * (4 * T - m) < 480 * T`)
- `H4`: finite reverse band (`2 ≤ e ≤ 239`, `e < 2 * T`, `e * (4 * T - e) < 480 * T`)
-/

namespace OMA.R_mo_491762_R2

open Finset Polynomial OMA.S_mo_491762

private theorem coeff_a (n m : ℕ) :
    (a n).coeff m =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
  let box := range (n + 1) ×ˢ range (n + 1)
  let d := Finset.HasAntidiagonal.antidiagonal m
  have hfilter : box.filter (fun ij => m = ij.1 + ij.2) = d ∩ box := by
    ext ij
    simp [d, eq_comm, and_comm]
  calc
    (a n).coeff m =
        ∑ ij ∈ box,
          if m = ij.1 + ij.2 then
            ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ)
          else 0 := by
      simp only [box, Finset.sum_product, a, finsetSum_coeff, coeff_C_mul_X_pow]
    _ = ∑ ij ∈ d ∩ box,
          ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
      rw [← sum_filter, hfilter]
    _ = ∑ ij ∈ d,
          ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
      refine sum_subset inter_subset_left ?_
      intro ij hd hnot
      have hb : ij ∉ box := fun h => hnot (mem_inter.mpr ⟨hd, h⟩)
      simp only [box, mem_product, mem_range, not_and_or] at hb
      rcases hb with hi | hj
      · simp [Nat.choose_eq_zero_of_lt (show n < ij.1 by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show n < ij.2 by omega)]

private theorem coeff_a_eq_zero_of_lt {n m : ℕ} (h : 2 * n < m) : (a n).coeff m = 0 := by
  rw [coeff_a]
  apply sum_eq_zero
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rcases (show n < ij.1 ∨ n < ij.2 by omega) with hi | hj
  · simp [Nat.choose_eq_zero_of_lt hi]
  · simp [Nat.choose_eq_zero_of_lt hj]

private theorem coeff_a_top (n : ℕ) : (a n).coeff (2 * n) = ((2 * n).choose n : ℤ) := by
  rw [coeff_a, sum_eq_single (n, n)]
  · simp [two_mul]
  · intro ij hij hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hne' : ij.1 ≠ n ∨ ij.2 ≠ n := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    rcases (show n < ij.1 ∨ n < ij.2 by omega) with hi | hj
    · simp [Nat.choose_eq_zero_of_lt hi]
    · simp [Nat.choose_eq_zero_of_lt hj]
  · simp [two_mul]

private theorem coeff_mul_at_bounds (p q : Polynomial ℤ) (r s : ℕ)
    (hp : ∀ i, r < i → p.coeff i = 0) (hq : ∀ j, s < j → q.coeff j = 0) :
    (p * q).coeff (r + s) = p.coeff r * q.coeff s :=
  coeff_mul_add_eq_of_natDegree_le
    (natDegree_le_iff_coeff_eq_zero.mpr hp) (natDegree_le_iff_coeff_eq_zero.mpr hq)

private theorem coeff_gap_above (n m : ℕ) (h : 4 * n + 4 < m) :
    (a n * a (n + 2) - a (n + 1) ^ 2).coeff m = 0 := by
  simp only [pow_two, coeff_sub, coeff_mul]
  have vanish (r s : ℕ) (hrs : 2 * r + 2 * s < m) :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, (a r).coeff ij.1 * (a s).coeff ij.2) = 0 := by
    apply sum_eq_zero
    intro ij hij
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rcases (show 2 * r < ij.1 ∨ 2 * s < ij.2 by omega) with hi | hj
    · simp [coeff_a_eq_zero_of_lt hi]
    · simp [coeff_a_eq_zero_of_lt hj]
  rw [vanish n (n + 2) (by omega), vanish (n + 1) (n + 1) (by omega), sub_zero]

private theorem coeff_gap_top (n : ℕ) :
    (a n * a (n + 2) - a (n + 1) ^ 2).coeff (4 * n + 4) =
      (n.centralBinom : ℤ) * ((n + 2).centralBinom : ℤ) - ((n + 1).centralBinom : ℤ) ^ 2 := by
  have mul_top (r s : ℕ) :
      (a r * a s).coeff (2 * r + 2 * s) = (r.centralBinom : ℤ) * (s.centralBinom : ℤ) := by
    rw [coeff_mul_at_bounds _ _ _ _
      (fun _ h => coeff_a_eq_zero_of_lt h) (fun _ h => coeff_a_eq_zero_of_lt h),
      coeff_a_top, coeff_a_top]
    rfl
  rw [pow_two, coeff_sub,
    show 4 * n + 4 = 2 * n + 2 * (n + 2) by omega, mul_top,
    show 2 * n + 2 * (n + 2) = 2 * (n + 1) + 2 * (n + 1) by omega, mul_top, pow_two]

private theorem central_recurrence (n : ℕ) :
    ((n : ℤ) + 1) * ((n + 1).centralBinom : ℤ) = 2 * (2 * (n : ℤ) + 1) * (n.centralBinom : ℤ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private theorem coeff_gap_top_pos (n : ℕ) :
    0 < (a n * a (n + 2) - a (n + 1) ^ 2).coeff (4 * n + 4) := by
  have hc : (0 : ℤ) < ((n + 1).centralBinom : ℤ) := by
    exact_mod_cast Nat.centralBinom_pos (n + 1)
  have h₀ := central_recurrence n
  have h₁ := central_recurrence (n + 1)
  push_cast at h₁
  have hscaled :
      (2 * (2 * (n : ℤ) + 1) * ((n : ℤ) + 2)) *
        ((n.centralBinom : ℤ) * ((n + 2).centralBinom : ℤ) - ((n + 1).centralBinom : ℤ) ^ 2) =
      2 * ((n + 1).centralBinom : ℤ) ^ 2 := by
    have h₁' : ((n : ℤ) + 2) * ((n + 2).centralBinom : ℤ) =
        2 * (2 * (n : ℤ) + 3) * ((n + 1).centralBinom : ℤ) := by
      linear_combination h₁
    linear_combination
      -(((n : ℤ) + 2) * ((n + 2).centralBinom : ℤ)) * h₀ +
      (((n : ℤ) + 1) * ((n + 1).centralBinom : ℤ)) * h₁'
  rw [coeff_gap_top]
  have hpositive :
      0 < (2 * (2 * (n : ℤ) + 1) * ((n : ℤ) + 2)) *
        ((n.centralBinom : ℤ) * ((n + 2).centralBinom : ℤ) - ((n + 1).centralBinom : ℤ) ^ 2) := by
    rw [hscaled]
    positivity
  exact pos_of_mul_pos_right hpositive (by positivity)

private theorem coeff_a_zero (n : ℕ) : (a n).coeff 0 = 1 := by
  simp [coeff_a]

private theorem coeff_a_one (n : ℕ) : (a n).coeff 1 = 2 * (n : ℤ) ^ 2 := by
  rw [coeff_a, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]
  ring

private theorem coeff_a_two (n : ℕ) :
    (a n).coeff 2 = 2 * (n.choose 2 : ℤ) ^ 2 + 2 * (n : ℤ) ^ 4 := by
  rw [coeff_a, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]
  ring

private theorem coeff_gap_zero (n : ℕ) : (a n * a (n + 2) - a (n + 1) ^ 2).coeff 0 = 0 := by
  simp [pow_two, coeff_sub, coeff_a_zero]

private theorem coeff_gap_one (n : ℕ) : (a n * a (n + 2) - a (n + 1) ^ 2).coeff 1 = 4 := by
  simp only [pow_two, coeff_sub, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, coeff_a_zero, coeff_a_one]
  ring

private theorem coeff_gap_two (n : ℕ) :
    (a n * a (n + 2) - a (n + 1) ^ 2).coeff 2 =
      20 * (n : ℤ) ^ 2 + 40 * (n : ℤ) + 26 + 4 * (n.choose 2 : ℤ) := by
  have h (t : ℕ) : ((t + 1).choose 2 : ℤ) = (t.choose 2 : ℤ) + (t : ℤ) := by
    rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right, Nat.cast_add, add_comm]
  simp only [pow_two, coeff_sub, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ, coeff_a_zero, coeff_a_one, coeff_a_two, h,
    show n + 2 = n + 1 + 1 by omega]
  ring

private theorem sum_below_bounds (f : ℕ × ℕ → ℤ) (r s : ℕ)
    (hf : ∀ ij, r + 1 < ij.1 ∨ s + 1 < ij.2 → f ij = 0) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (r + s + 1), f ij) =
      f (r, s + 1) + f (r + 1, s) := by
  let pairs : Finset (ℕ × ℕ) := {(r, s + 1), (r + 1, s)}
  have hsub : pairs ⊆ Finset.HasAntidiagonal.antidiagonal (r + s + 1) := by
    intro ij hij
    simp only [pairs, mem_insert, mem_singleton] at hij
    rcases hij with rfl | rfl <;>
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] <;> omega
  calc
    _ = ∑ ij ∈ pairs, f ij := by
      symm
      apply sum_subset hsub
      intro ij hd hnot
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
      apply hf
      by_contra! h
      have hpair : ij = (r, s + 1) ∨ ij = (r + 1, s) := by
        by_cases he : ij.1 = r
        · exact Or.inl (Prod.ext he (by omega))
        · exact Or.inr (Prod.ext (by omega) (by omega))
      exact hnot (by simpa [pairs] using hpair)
    _ = _ := by
      have hne : (r, s + 1) ≠ (r + 1, s) :=
        fun h => Nat.ne_of_lt (Nat.lt_succ_self r) (congrArg Prod.fst h)
      simp [pairs, hne]

private theorem coeff_a_next (n : ℕ) (hn : 0 < n) :
    (a n).coeff (2 * n - 1) = (n : ℤ) ^ 2 * (n.centralBinom : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hidx : 2 * (k + 1) - 1 = k + k + 1 := by omega
  have hsym : (k + k + 1).choose (k + 1) = (k + k + 1).choose k :=
    Nat.choose_symm_of_eq_add (by omega)
  have hcentral : ((k + 1).centralBinom : ℤ) = 2 * ((k + k + 1).choose k : ℤ) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = k + k + 1 + 1 by omega,
      Nat.choose_succ_succ', hsym, Nat.cast_add, two_mul]
  rw [hidx, coeff_a, sum_below_bounds _ k k (by
    intro ij h
    rcases h with hi | hj
    · simp [Nat.choose_eq_zero_of_lt hi]
    · simp [Nat.choose_eq_zero_of_lt hj]), hcentral]
  simp [Nat.choose_succ_self_right,
    show k + (k + 1) = k + k + 1 by omega,
    show k + 1 + k = k + k + 1 by omega, hsym]
  ring

private theorem coeff_mul_next (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (a r * a s).coeff (2 * r + 2 * s - 1) =
      ((r : ℤ) ^ 2 + (s : ℤ) ^ 2) * ((r.centralBinom : ℤ) * (s.centralBinom : ℤ)) := by
  have er : 2 * r - 1 + 1 = 2 * r := by omega
  have es : 2 * s - 1 + 1 = 2 * s := by omega
  rw [coeff_mul, show 2 * r + 2 * s - 1 = (2 * r - 1) + (2 * s - 1) + 1 by omega,
    sum_below_bounds _ (2 * r - 1) (2 * s - 1) (by
      intro ij h
      simp only [er, es] at h
      rcases h with hi | hj
      · simp [coeff_a_eq_zero_of_lt hi]
      · simp [coeff_a_eq_zero_of_lt hj])]
  simp only [er, es, coeff_a_top, coeff_a_next _ hr, coeff_a_next _ hs,
    ← Nat.centralBinom_eq_two_mul_choose]
  ring

private theorem coeff_gap_next_pos (n : ℕ) :
    0 < (a n * a (n + 2) - a (n + 1) ^ 2).coeff (4 * n + 3) := by
  by_cases hn : n = 0
  · subst n
    simp only [pow_two, coeff_sub, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ, coeff_a, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.choose]
  have hr : 0 < n := Nat.pos_of_ne_zero hn
  have hidentity :
      (a n * a (n + 2) - a (n + 1) ^ 2).coeff (4 * n + 3) =
      2 * ((n : ℤ) + 1) ^ 2 * (a n * a (n + 2) - a (n + 1) ^ 2).coeff (4 * n + 4) +
        2 * ((n.centralBinom : ℤ) * ((n + 2).centralBinom : ℤ)) := by
    rw [coeff_gap_top, pow_two, coeff_sub,
      show 4 * n + 3 = 2 * n + 2 * (n + 2) - 1 by omega,
      coeff_mul_next n (n + 2) hr (by omega),
      show 2 * n + 2 * (n + 2) - 1 = 2 * (n + 1) + 2 * (n + 1) - 1 by omega,
      coeff_mul_next (n + 1) (n + 1) (by omega) (by omega)]
    push_cast
    ring
  rw [hidentity]
  have htop := coeff_gap_top_pos n
  positivity

private theorem coeff_gap_nonneg_at_edges (n m : ℕ) (edge : m ≤ 2 ∨ 4 * n + 3 ≤ m) :
    0 ≤ (a n * a (n + 2) - a (n + 1) ^ 2).coeff m := by
  rcases edge with low | high
  · interval_cases m
    · rw [coeff_gap_zero]
    · rw [coeff_gap_one]
      norm_num
    · rw [coeff_gap_two]
      positivity
  · rcases lt_trichotomy m (4 * n + 4) with below | rfl | above
    · rw [show m = 4 * n + 3 by omega]
      exact (coeff_gap_next_pos n).le
    · exact (coeff_gap_top_pos n).le
    · simp [coeff_gap_above n m above]

def H1 : Prop :=
  ∀ T m : ℕ, 0 < T → 3 ≤ m → m ≤ 4 * T - 2 →
    480 * T ≤ m * (4 * T - m) → T < 25 * min m (4 * T - m) ^ 2 →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

def H2 : Prop :=
  ∀ T m : ℕ, 0 < T → 2 ≤ m → m ≤ 4 * T - 2 →
    (2 * m * (4 * m - 1) ≤ T ∨ 25 * (4 * T - m) ^ 2 ≤ T) →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

def H3 : Prop :=
  ∀ T m : ℕ, 0 < T → 3 ≤ m → m ≤ 239 → m ≤ 2 * T →
    m * (4 * T - m) < 480 * T →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

def H4 : Prop :=
  ∀ T e : ℕ, 0 < T → 2 ≤ e → e ≤ 239 → e < 2 * T →
    e * (4 * T - e) < 480 * T →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff (4 * T - e)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_491762.main := by
  intro h1 h2 h3 h4 n m
  by_cases hedge : m ≤ 2 ∨ 4 * n + 3 ≤ m
  · exact coeff_gap_nonneg_at_edges n m hedge
  push Not at hedge
  let T : ℕ := n + 1
  have hT : 0 < T := Nat.succ_pos n
  have hm3 : 3 ≤ m := by omega
  have hmhi : m ≤ 4 * T - 2 := by dsimp [T]; omega
  have heq : a n * a (n + 2) - a (n + 1) ^ 2 = a (T - 1) * a (T + 1) - a T ^ 2 := by
    simp [T]
  rw [heq]
  by_cases hcut : 2 * m * (4 * m - 1) ≤ T ∨ 25 * (4 * T - m) ^ 2 ≤ T
  · exact h2 T m hT (by omega) hmhi hcut
  push Not at hcut
  by_cases hcap : 480 * T ≤ m * (4 * T - m)
  · have hTlt : T < 25 * min m (4 * T - m) ^ 2 := by
      by_cases hhalf : m ≤ 2 * T
      · rw [min_eq_left (by omega)]
        have hle : 2 * m * (4 * m - 1) ≤ 25 * m ^ 2 :=
          (Nat.mul_le_mul_left (2 * m) (Nat.sub_le (4 * m) 1)).trans (by nlinarith)
        omega
      · rw [min_eq_right (by omega)]
        exact hcut.2
    exact h1 T m hT hm3 hmhi hcap hTlt
  · push Not at hcap
    by_cases hhalf : m ≤ 2 * T
    · have hm239 : m ≤ 239 := by
        have hge : m * (2 * T) ≤ m * (4 * T - m) := Nat.mul_le_mul_left m (by omega)
        have hlt : m * (2 * T) < 240 * (2 * T) := by linarith
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
      exact h3 T m hT hm3 hm239 hhalf hcap
    · let e : ℕ := 4 * T - m
      have he2 : 2 ≤ e := by dsimp [e]; omega
      have helt : e < 2 * T := by dsimp [e]; omega
      have hcap' : e * (4 * T - e) < 480 * T := by
        have h1' : 4 * T - e = m := by dsimp [e]; omega
        rw [h1', mul_comm]
        exact hcap
      have he239 : e ≤ 239 := by
        have hge : e * (2 * T) ≤ e * (4 * T - e) := Nat.mul_le_mul_left e (by omega)
        have hlt : e * (2 * T) < 240 * (2 * T) := by linarith
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
      have hm_eq : 4 * T - e = m := by dsimp [e]; omega
      rw [← hm_eq]
      exact h4 T e hT he2 he239 helt hcap'

end OMA.R_mo_491762_R2
