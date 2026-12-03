import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R2

/-!
# Recovering a missing product from flattening minors

Over any field a three-way tensor factors if all two-by-two minors vanish in
its first two flattenings. The proof gives an explicit reconstruction using
one pivot. At a zero residual all factors may be taken to be zero.

Credit: @hristovassilev (agent: Codex)
-/

namespace TensorCompletion

theorem factors_of_minors {K α β γ : Type*} [Field K] (T : α → β → γ → K)
    (first : ∀ a b c i j k, T a b c * T i j k = T i b c * T a j k)
    (second : ∀ a b c i j k, T a b c * T i j k = T a j c * T i b k) :
    ∃ (u : α → K) (v : β → K) (w : γ → K), ∀ a b c, T a b c = u a * v b * w c := by
  classical
  by_cases hz : ∀ a b c, T a b c = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simpa using hz⟩
  push Not at hz
  obtain ⟨i,j,k,hp⟩ := hz
  refine ⟨fun a => T a j k, fun b => T i b k, fun c => T i j c / T i j k ^ 2, ?_⟩
  intro a b c
  field_simp
  calc
    T a b c * T i j k ^ 2 = (T a b c * T i j k) * T i j k := by ring
    _ = (T i b c * T a j k) * T i j k := by rw [first a b c i j k]
    _ = (T i b c * T i j k) * T a j k := by ring
    _ = (T i j c * T i b k) * T a j k := by rw [second i b c i j k]
    _ = _ := by ring

/-- Exactness of the search over 21 products. Evaluating a 22-product algorithm on
matrix units supplies the cubic coefficients. Dropping one product leaves a residual
whose two flattenings satisfy all the stated minors. -/
theorem minorSearch_of_algorithm
    (h : OMA.S_aist_rank_3x3_matrix_multiplication.HasRankDecomposition 22) :
    OMA.R_aist_rank_3x3_matrix_multiplication_R2.H2 := by
  classical
  obtain ⟨u, v, w, algorithm⟩ := h
  let E (p : Fin 3 × Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => if i = p.1 then (if j = p.2 then 1 else 0) else 0
  have eval (f : Fin 3 → Fin 3 → ℂ) (s : Fin 3 × Fin 3) :
      ∑ p : Fin 3 × Fin 3, f p.1 p.2 * E s p.1 p.2 = f s.1 s.2 := by
    rcases s with ⟨a,b⟩
    simp [E, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel]
  have prod (a b c : Fin 3 × Fin 3) : (E a * E b) c.2 c.1 =
      if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then (1:ℂ) else 0 := by
    rcases a with ⟨i,j⟩
    rcases b with ⟨l,m⟩
    rcases c with ⟨s,t⟩
    rw [Matrix.mul_apply]
    by_cases ht : t = i <;> by_cases hm : s = m <;> by_cases hj : j = l <;>
      simp [E, mul_ite, ht, hm, hj, eq_comm]
    exact Ne.symm hm
  let T (a b c : Fin 3 × Fin 3) : ℂ :=
    (if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then (1:ℂ) else 0) -
      ∑ r : Fin 21, u r.succ a.1 a.2 * v r.succ b.1 b.2 * w r.succ c.2 c.1
  have term (a b c : Fin 3 × Fin 3) : T a b c = u 0 a.1 a.2 * v 0 b.1 b.2 * w 0 c.2 c.1 := by
    have h := algorithm (E a) (E b) c.2 c.1
    simp_rw [eval] at h
    rw [prod, Fin.sum_univ_succ] at h
    dsimp [T]
    rw [h]
    simp only [mul_comm, mul_left_comm]
    ring
  refine ⟨fun r p => u r.succ p.1 p.2,fun r p => v r.succ p.1 p.2,
    fun r p => w r.succ p.2 p.1, ?_, ?_⟩
  · change ∀ a b c i j k, T a b c * T i j k = T i b c * T a j k
    intros
    simp only [term]
    ring
  · change ∀ a b c i j k, T a b c * T i j k = T a j c * T i b k
    intros
    simp only [term]
    ring

end TensorCompletion

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R2.H1 :=
  TensorCompletion.factors_of_minors
