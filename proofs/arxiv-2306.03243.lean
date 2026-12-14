import OMAStatements.S_arxiv_2306_03243
import Mathlib

/-!
# A persistent mixed imitation and best-response trajectory never reaches equilibrium

A four-agent coordinating network with imitators and best-responders, an initial state and a
periodic activation sequence that activates every agent infinitely often produce a periodic
orbit none of whose states is an equilibrium.

Source of the Lean proof: the-omega-institute/trureturing, file
D5/S3/ConceptDynamics/DecisionValue/MixedImitationBestResponseCycle.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: metadata header removed, the definitions
taken from the statement file instead of being repeated, and a final bridge to the statement.
-/

open OMA.S_arxiv_2306_03243


private def q1 (i j : Fin 4) : Prop :=
  i ≠ j ∧ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))

private def q2 (i : Fin 4) : Bool := i != 1

private def q3 (i : Fin 4) (s r : Bool) : ℝ :=
  (![1, 3, 4, 4] : Fin 4 → ℝ) i * (if s = false ∧ r = false then 1 else 0) +
  (![0, 2, 1, 3] : Fin 4 → ℝ) i * (if s = false ∧ r = true then 1 else 0) +
  (![0, 2, 0, 3] : Fin 4 → ℝ) i * (if s = true ∧ r = false then 1 else 0) +
  (![4, 3, 4, 4] : Fin 4 → ℝ) i * (if s = true ∧ r = true then 1 else 0)

private def orbit : Fin 8 → Fin 4 → Bool :=
  ![![true, false, true, true], ![true, false, true, false],
    ![true, true, true, false], ![true, true, false, false],
    ![false, true, false, false], ![false, true, false, true],
    ![false, false, false, true], ![false, false, true, true]]

private def q4 (t : ℕ) : Fin 4 :=
  ![2, 0, 3, 1] (Fin.ofNat 4 t)

private theorem q5 : Symmetric q1 := by
  intro i j h
  rcases h with ⟨hne, hgap⟩
  refine ⟨Ne.symm hne, ?_⟩
  rintro (⟨hzero, htwo⟩ | ⟨htwo, hzero⟩)
  · exact hgap (Or.inr ⟨htwo, hzero⟩)
  · exact hgap (Or.inl ⟨hzero, htwo⟩)

private theorem q6 : Std.Irrefl q1 := by
  refine ⟨?_⟩
  intro i h
  exact h.1 rfl

private theorem q7 : ∀ i,
    max (q3 i true false) (q3 i false true) <
      min (q3 i false false) (q3 i true true) := by
  intro i
  fin_cases i <;> dsimp only [q3] <;> norm_num

private theorem q8 : IsPersistent q4 := by
  intro i t
  fin_cases i
  · refine ⟨4 * t + 1, by omega, ?_⟩
    dsimp only [q4, Fin.ofNat]
    norm_num [Nat.add_mod, Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨4 * t + 3, by omega, ?_⟩
    dsimp only [q4, Fin.ofNat]
    norm_num [Nat.add_mod, Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨4 * t, by omega, ?_⟩
    dsimp only [q4, Fin.ofNat]
    norm_num [Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨4 * t + 2, by omega, ?_⟩
    dsimp only [q4, Fin.ofNat]
    norm_num [Nat.add_mod, Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem q9 (t : ℕ) : q4 (t + 8) = q4 t := by
  unfold q4
  exact congrArg (![2, 0, 3, 1] : Fin 4 → Fin 4) (Fin.ext (Nat.add_mul_mod_self_left t 4 2))

private def q10 : Fin 8 → Fin 4 → ℕ :=
  ![![4, 6, 4, 11], ![0, 7, 0, 10], ![4, 8, 4, 9], ![4, 7, 5, 10],
    ![1, 6, 5, 11], ![0, 7, 2, 10], ![1, 8, 5, 9], ![1, 7, 4, 10]]

private def q11 (r : Fin 8) (s : Bool) : ℕ :=
  (if s then (![9, 8, 8, 7, 6, 7, 7, 8] : Fin 8 → ℕ)
    else ![6, 7, 7, 8, 9, 8, 8, 7]) r

private theorem q12 (r : Fin 8) (i : Fin 4) :
    utility q1 q3 (orbit r) i = (q10 r i : ℝ) := by
  fin_cases r <;> fin_cases i <;> unfold utility
  all_goals simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals dsimp only [q1, q3, orbit, q10]
  all_goals norm_num [Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem q13 (r : Fin 8) (s : Bool) :
    utility q1 q3 (Function.update (orbit r) 1 s) 1 = (q11 r s : ℝ) := by
  fin_cases r <;> cases s <;> unfold utility
  all_goals rw [Finset.sum_filter]
  all_goals simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Function.update_apply]
  all_goals dsimp only [q1, q3, orbit, q11]
  all_goals norm_num [Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private instance (i j : Fin 4) : Decidable (q1 i j) := by
  unfold q1
  infer_instance

private def q14 (r : Fin 8) (i : Fin 4) (s : Bool) : Bool :=
  decide (∃ j, q1 i j ∧ orbit r j = s ∧ ∀ k, q1 i k → q10 r k ≤ q10 r j)

private theorem q15 (r : Fin 8) (i : Fin 4) (s : Bool) :
    hasMaximizer q1 q3 (orbit r) i s ↔ q14 r i s = true := by
  simp only [hasMaximizer, q12, Nat.cast_le, q14, decide_eq_true_eq]

private def q16 (r : Fin 8) (i : Fin 4) : Fin 4 → Bool :=
  Function.update (orbit r) i (if q2 i then
    if q14 r i false then
      if q14 r i true then orbit r i else false
    else if q14 r i true then true else orbit r i
  else if q11 r false < q11 r true then true
    else if q11 r true < q11 r false then false else orbit r i)

private theorem q17 (r : Fin 8) (i : Fin 4) :
    step q1 q2 q3 (orbit r) i = q16 r i := by
  by_cases h : i = 1
  · subst i
    simp [step, update, q16, q2, q13]
  · have hk : q2 i = true := by simpa [q2] using h
    simp only [step, update, q16, hk, if_true, q15]

private theorem q18 :
    step q1 q2 q3 (orbit 0) (q4 0) = orbit 0 ∧
    step q1 q2 q3 (orbit 0) (q4 1) = orbit 0 := by
  simp only [q17]
  decide

private theorem q19 (r : Fin 8) :
    step q1 q2 q3 (orbit r) (q4 (r.val + 2)) =
      orbit ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
  rw [q17]
  fin_cases r <;> decide

private theorem q20 (t : ℕ) (ht : t ≤ 10) :
    traj q1 q2 q3 (orbit 0) q4 t =
      if t < 2 then orbit 0 else orbit ⟨(t - 2) % 8, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨hzero, hone⟩ := q18
  have h0 : step q1 q2 q3 (orbit 0) (q4 2) =
      orbit 1 := q19 0
  have h1 : step q1 q2 q3 (orbit 1) (q4 3) =
      orbit 2 := q19 1
  have h2 : step q1 q2 q3 (orbit 2) (q4 4) =
      orbit 3 := q19 2
  have h3 : step q1 q2 q3 (orbit 3) (q4 5) =
      orbit 4 := q19 3
  have h4 : step q1 q2 q3 (orbit 4) (q4 6) =
      orbit 5 := q19 4
  have h5 : step q1 q2 q3 (orbit 5) (q4 7) =
      orbit 6 := q19 5
  have h6 : step q1 q2 q3 (orbit 6) (q4 8) =
      orbit 7 := q19 6
  have h7 : step q1 q2 q3 (orbit 7) (q4 9) =
      orbit 0 := q19 7
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨
      t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [traj]
  all_goals norm_num [hzero, hone, h0, h1, h2, h3, h4, h5, h6, h7] <;> rfl

private theorem q21 (t : ℕ) (ht : 2 ≤ t) :
    traj q1 q2 q3 (orbit 0) q4 (t + 8) =
      traj q1 q2 q3 (orbit 0) q4 t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hsmall : t < 2
    · have heq : t = 1 := by omega
      subst t
      rw [q20 10 (by omega), q20 2 (by omega)]
      rfl
    · change step q1 q2 q3
        (traj q1 q2 q3 (orbit 0) q4 (t + 8)) (q4 (t + 8)) =
          step q1 q2 q3 (traj q1 q2 q3 (orbit 0) q4 t)
            (q4 t)
      rw [q9]
      exact congrArg (fun x => traj._sunfold q1 q2 q3 x
        (fun _ => q4 t) 1) (ih (by omega))

private theorem q22 (t : ℕ) :
    traj q1 q2 q3 (orbit 0) q4 (t + 2) =
      traj q1 q2 q3 (orbit 0) q4 (t % 8 + 2) := by
  have hp : Function.Periodic
      (fun k => traj q1 q2 q3 (orbit 0) q4 (k + 2)) 8 := by
    intro k
    exact q21 (k + 2) (by omega)
  exact (hp.map_mod_nat t).symm

private theorem q23 {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (h : IsEquilibrium adj imitator pay x) (i : Fin n) :
    step adj imitator pay x i = x := by
  exact h (fun _ => i) 1

private theorem q24 (r : Fin 8) :
    ¬ IsEquilibrium q1 q2 q3 (orbit r) := by
  intro h
  have hfixed := q23 q1 q2 q3 (orbit r) h (q4 (r.val + 2))
  have hmoved : orbit r ≠ orbit ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases r <;> decide
  exact hmoved (hfixed.symm.trans (q19 r))

private theorem q25 (t : ℕ) :
    ¬ IsEquilibrium q1 q2 q3 (traj q1 q2 q3 (orbit 0) q4 t) := by
  by_cases hsmall : t < 2
  · rw [q20 t (by omega), if_pos hsmall]
    exact q24 0
  · have heq : t = (t - 2) + 2 := by omega
    rw [heq, q22]
    rw [q20 ((t - 2) % 8 + 2) (by omega), if_neg (by omega)]
    exact q24 _

/-- A four-agent network disproves equilibration under every persistent sequence. -/
theorem q26 : ¬ ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
      Symmetric adj → Std.Irrefl adj →
      ∀ (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ),
        (∀ i, max (pay i true false) (pay i false true) <
          min (pay i false false) (pay i true true)) →
        ∀ (x : Fin n → Bool) (a : ℕ → Fin n), IsPersistent a →
          ∃ t, IsEquilibrium adj imitator pay (traj adj imitator pay x a t) := by
  intro h
  obtain ⟨t, ht⟩ := h 4 q1 q5 q6 q2 q3
    q7 (orbit 0) q4 q8
  exact q25 t ht


theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03243.main :=
  q26
