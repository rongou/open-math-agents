import OMAReductions.R_Green100_green_100_parts_ii_R1

/-!
# Finite word models for Green 100(ii)

Given a board hyperlinear model, evaluate signed words using genuine matrix inverses.
A finite set of relators can be made arbitrarily accurate while a fixed nonidentity
word remains more than 1/8 away from the identity. The estimates also cover empty
words and dimension zero under the board's totalized division.
-/

namespace Green100.FiniteModels

open scoped Matrix.Norms.Frobenius
abbrev q0 (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

theorem q1 {n : ℕ} (u v : q0 n) :
    hsDist u v = ‖u.val - v.val‖ / Real.sqrt n := by
  rw [hsDist, Real.sqrt_div (by positivity), Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [Matrix.sub_apply]

theorem q2 {n : ℕ} (u v : q0 n) : hsDist u v = hsDist v u := by
  simp only [q1, norm_sub_rev u.val v.val]

theorem q3 {n : ℕ} (u v w : q0 n) :
    hsDist u w ≤ hsDist u v + hsDist v w := by
  simp only [q1, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [dist_eq_norm] using dist_triangle u.val v.val w.val

private theorem q4 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖M i j‖ ^ 2 = (Matrix.trace (star M * M)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm]

theorem q5 {n : ℕ} (a u v : q0 n) :
    hsDist (a * u) (a * v) = hsDist u v := by
  unfold hsDist
  congr 2
  change (∑ i, ∑ j, ‖((a.val * u.val - a.val * v.val) i j)‖ ^ 2) =
    ∑ i, ∑ j, ‖((u.val - v.val) i j)‖ ^ 2
  rw [← mul_sub, q4, q4, star_mul, mul_assoc,
    ← mul_assoc (star a.val), a.property.1, one_mul]

/-- Evaluate a signed word; the sign `true` denotes a generator and `false` its inverse. -/
abbrev q6 {A H : Type*} [Group H] (v : A → H) (t : List (A × Bool)) : H :=
  FreeGroup.lift v (FreeGroup.mk t)

private theorem q7 {A H : Type*} [Group H] (v : A → H) :
    q6 v [] = 1 := rfl

private theorem q8 {A H : Type*} [Group H] (v : A → H) (a : A) (b : Bool)
    (t : List (A × Bool)) :
    q6 v ((a, b) :: t) = (if b then v a else (v a)⁻¹) * q6 v t := by
  cases b <;> rfl

/-- A finite multiplication table containing the positive generators and all suffix values. -/
private def q9 {A G : Type*} [Group G] [DecidableEq G] (s : A → G) :
    List (A × Bool) → Finset G
  | [] => {1}
  | (a, b) :: t => insert (s a) (insert (q6 s ((a, b) :: t)) (q9 s t))

private theorem q10 {A G : Type*} [Group G] [DecidableEq G]
    (s : A → G) (t : List (A × Bool)) : q6 s t ∈ q9 s t := by
  cases t with
  | nil => simp [q9]
  | cons l t => cases l; simp [q9]

/-- Each signed letter costs one multiplication error. The additional term accounts
for the board's approximate normalization at the empty word. -/
private theorem q11 {A G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (s : A → G) (θ : G → q0 n) (F : Finset G) (ε : ℝ)
    (hm : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε)
    (hi : 1 ∈ F → hsDist (θ 1) 1 < ε)
    (t : List (A × Bool)) (ht : q9 s t ⊆ F) :
    hsDist (q6 (θ ∘ s) t) (θ (q6 s t)) < (t.length + 1 : ℝ) * ε := by
  induction t with
  | nil =>
    simpa [q7, q2 (1 : q0 n)] using hi (ht (by simp [q9]))
  | cons l t ih =>
    obtain ⟨a, b⟩ := l
    have hsub : q9 s t ⊆ F := fun _ hx => ht (by simp [q9, hx])
    have ha : s a ∈ F := ht (by simp [q9])
    have htail := hsub (q10 s t)
    have hword := ht (q10 s ((a, b) :: t))
    have hprev := ih hsub
    cases b with
    | true =>
      simp only [q8, if_true, Function.comp_apply] at hword ⊢
      have hstep := hm (s a) ha (q6 s t) htail hword
      have htri := q3 (θ (s a) * q6 (θ ∘ s) t)
        (θ (s a) * θ (q6 s t)) (θ (s a * q6 s t))
      rw [q5] at htri
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    | false =>
      simp only [q8, Bool.false_eq_true, if_false, Function.comp_apply] at hword ⊢
      have hstep := hm (s a) ha ((s a)⁻¹ * q6 s t) hword (by simpa using htail)
      simp only [mul_inv_cancel_left] at hstep
      have htri := q3 (q6 (θ ∘ s) t) (θ (q6 s t))
        (θ (s a) * θ ((s a)⁻¹ * q6 s t))
      rw [q2 (θ (q6 s t))] at htri
      rw [← q5 (θ (s a)), mul_inv_cancel_left]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- A hyperlinear group admits finite-dimensional models of any finite list of true
relators, while any selected nonidentity word stays uniformly separated. -/
theorem q12 {A G : Type*} [Group G] (hG : IsHyperlinear G) (s : A → G)
    (R : Finset (List (A × Bool))) (w : List (A × Bool))
    (hR : ∀ r ∈ R, q6 s r = 1) (hw : q6 s w ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (u : A → q0 n), (∀ r ∈ R, hsDist (q6 u r) 1 < δ) ∧
      (1 / 8 : ℝ) < hsDist (q6 u w) 1 := by
  classical
  let W := insert w R
  let F := insert (1 : G) (W.biUnion (q9 s))
  let K : ℝ := (W.sup List.length : ℕ) + 2
  let η := min δ (1 / 8)
  have hK : 0 < K := by dsimp [K]; positivity
  have hη : 0 < η := lt_min hδ (by norm_num)
  let ε := η / K
  have hε : 0 < ε := div_pos hη hK
  have hKε : K * ε = η := by dsimp [ε]; field_simp
  obtain ⟨n, θ, hm, hi, hs⟩ := hG F ε hε
  have h1 : (1 : G) ∈ F := Finset.mem_insert_self ..
  have hF (t) (ht : t ∈ W) : q9 s t ⊆ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t, ht, hx⟩)
  have hbound (t) (ht : t ∈ W) :
      hsDist (q6 (θ ∘ s) t) (θ (q6 s t)) + hsDist (θ 1) 1 < η := by
    have herr := q11 s θ F ε hm hi t (hF t ht)
    have hlen : (t.length : ℝ) ≤ (W.sup List.length : ℕ) := by
      exact_mod_cast (Finset.le_sup (f := List.length) ht)
    calc
      _ < (t.length + 1 : ℝ) * ε + ε := add_lt_add herr (hi h1)
      _ = (t.length + 2 : ℝ) * ε := by ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hε.le
      _ = η := hKε
  refine ⟨n, θ ∘ s, ?_, ?_⟩
  · intro r hr
    have hb := hbound r (Finset.mem_insert_of_mem hr)
    rw [hR r hr] at hb
    exact ((q3 _ (θ 1) _).trans_lt hb).trans_le (min_le_left ..)
  · have hwW : w ∈ W := Finset.mem_insert_self ..
    have hb := hbound w hwW
    have hsep := hs _ (hF w hwW (q10 s w)) 1 h1 hw
    have ht₁ := q3 (θ (q6 s w)) (q6 (θ ∘ s) w) (θ 1)
    have ht₂ := q3 (q6 (θ ∘ s) w) 1 (θ 1)
    rw [q2 (θ (q6 s w)) (q6 (θ ∘ s) w)] at ht₁
    rw [q2 1] at ht₂
    have hη8 : η ≤ 1 / 8 := min_le_right ..
    linarith

end Green100.FiniteModels

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1.H1 := by
  intro k R w G inst s hyperlinear relators nonidentity δ positive
  exact Green100.FiniteModels.q12 hyperlinear s R w
    relators nonidentity positive
