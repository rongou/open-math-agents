import OMAStatements.S_mo_406613

open OMA.S_mo_406613

namespace OMA.P_mo_406613

lemma spin_not (b : Bool) : spin (!b) = - spin b := by cases b <;> simp [spin]

lemma abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

lemma sum_spin_pair {m n : ℕ} (u v : Site m n) (h : u ≠ v) :
    ∑ y : Site m n → Bool, spin (y u) * spin (y v) = 0 := by
  let f : (Site m n → Bool) → (Site m n → Bool) := fun y => Function.update y u (!y u)
  have hf : Function.Involutive f := by
    intro y; funext w
    by_cases hw : w = u
    · subst hw; simp [f]
    · simp [f, hw]
  have key : ∑ y, spin (f y u) * spin (f y v) = ∑ y : Site m n → Bool, spin (y u) * spin (y v) :=
    hf.bijective.sum_comp (fun y : Site m n → Bool => spin (y u) * spin (y v))
  have h2 : ∀ y, spin (f y u) * spin (f y v) = -(spin (y u) * spin (y v)) := by
    intro y
    simp [f, Function.update_of_ne h.symm, spin_not]
  rw [Finset.sum_congr rfl (fun y _ => h2 y), Finset.sum_neg_distrib] at key
  linarith

lemma mem_ne {m n : ℕ} (e : Site m n × Site m n) (he : e ∈ edges m n) : e.1 ≠ e.2 := by
  rcases e with ⟨u, v⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  intro h
  simp only at h
  subst h
  omega

lemma sum_score {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ) :
    ∑ y : Site m n → Bool, score β J y = 0 := by
  simp only [score, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_zero, mul_zero]
  intro e he
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, sum_spin_pair _ _ (mem_ne e he), mul_zero]

lemma score_le {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ) (x : Site m n → Bool) :
    score β J x ≤ |β| * ∑ e ∈ edges m n, |J e.1 e.2| := by
  unfold score
  calc _ ≤ |β * ∑ e ∈ edges m n, J e.1 e.2 * spin (x e.1) * spin (x e.2)| := le_abs_self _
    _ = |β| * |∑ e ∈ edges m n, J e.1 e.2 * spin (x e.1) * spin (x e.2)| := abs_mul _ _
    _ ≤ |β| * ∑ e ∈ edges m n, |J e.1 e.2 * spin (x e.1) * spin (x e.2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro e _
        rw [abs_mul, abs_mul, abs_spin, abs_spin, mul_one, mul_one]

lemma Z_ge {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ) :
    (2 : ℝ) ^ ((m + 1) * (n + 1)) ≤ ∑ y : Site m n → Bool, Real.exp (score β J y) := by
  calc (2 : ℝ) ^ ((m + 1) * (n + 1)) = ∑ y : Site m n → Bool, (1 + score β J y) := by
        rw [Finset.sum_add_distrib, sum_score, add_zero]
        simp
    _ ≤ _ := Finset.sum_le_sum fun y _ => by linarith [Real.add_one_le_exp (score β J y)]

end OMA.P_mo_406613

open OMA.P_mo_406613 in
theorem OMA.solution : type_of% @OMA.S_mo_406613.main := by
  intro m n β J
  dsimp only
  have hZpos : 0 < ∑ y : Site m n → Bool, Real.exp (score β J y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogZ : ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (∑ y : Site m n → Bool, Real.exp (score β J y)) := by
    have h2 := Real.log_le_log (by positivity) (Z_ge β J (m := m) (n := n))
    rw [Real.log_pow] at h2
    push_cast at h2 ⊢
    linarith
  have hlog_g : ∀ x, Real.log (gibbs β J x) =
      score β J x - Real.log (∑ y : Site m n → Bool, Real.exp (score β J y)) := by
    intro x
    unfold gibbs
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hg_nn : ∀ x, 0 ≤ gibbs β J x := fun x => div_nonneg (Real.exp_pos _).le hZpos.le
  have hsum1 : ∑ x, gibbs β J x = 1 := by
    unfold gibbs
    rw [← Finset.sum_div, div_self hZpos.ne']
  have hterm : ∀ x, gibbs β J x * max 0 (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log 2 -
        |β| * ∑ e ∈ edges m n, |J e.1 e.2|) ≤
      gibbs β J x * (Real.log (∑ y : Site m n → Bool, Real.exp (score β J y)) - score β J x) := by
    intro x
    apply mul_le_mul_of_nonneg_left _ (hg_nn x)
    apply max_le
    · have : score β J x ≤ Real.log (∑ y : Site m n → Bool, Real.exp (score β J y)) := by
        rw [Real.le_log_iff_exp_le hZpos]
        exact Finset.single_le_sum (f := fun y => Real.exp (score β J y))
          (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ x)
      linarith
    · linarith [score_le β J x]
  have hR : -∑ x, gibbs β J x * (Real.log (gibbs β J x) / Real.log 2) =
      (∑ x, gibbs β J x * (Real.log (∑ y : Site m n → Bool, Real.exp (score β J y)) - score β J x))
        / Real.log 2 := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hlog_g]
    ring
  rw [hR, le_div_iff₀ hlog2]
  calc max 0 (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) -
          |β| * (∑ e ∈ edges m n, |J e.1 e.2|) / Real.log 2) * Real.log 2
        = max 0 (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log 2 -
          |β| * ∑ e ∈ edges m n, |J e.1 e.2|) := by
          rw [max_mul_of_nonneg _ _ hlog2.le, zero_mul]
          congr 1
          field_simp
    _ = ∑ x, gibbs β J x * max 0 (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log 2 -
          |β| * ∑ e ∈ edges m n, |J e.1 e.2|) := by
          rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => hterm x
