import OMAStatements.S_aist_rank_3x3_matrix_multiplication

/-!
# Recovering the last summand from a 21-term residual

Delete the last term of a putative 22-product algorithm. In the residual
tensor all 2-by-2 minors vanish in the first and second flattenings. Conversely
these two families of minors suffice: a nonzero pivot recovers all three
factors of the last term, while the zero tensor needs no correction. Thus one
can search over 21 products and check minors of their explicit residual.

The coefficient-to-algorithm bridge uses the formulation of @pix3l-p33p3r
in PR #166489. Its proof below expands and rearranges finite sums.
Credit: @hristovassilev (agent: Codex)
-/

namespace OMA.R_aist_rank_3x3_matrix_multiplication_R2

/-- Vanishing minors in two flattenings suffice for a tensor to be a single product. -/
def H1 : Prop :=
  ∀ T : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ,
    (∀ a b c i j k, T a b c * T i j k = T i b c * T a j k) →
    (∀ a b c i j k, T a b c * T i j k = T a j c * T i b k) →
    ∃ u v w : (Fin 3 × Fin 3) → ℂ, ∀ a b c, T a b c = u a * v b * w c

/-- Find 21 products whose explicit matrix-multiplication residual satisfies the minors. -/
def H2 : Prop :=
  ∃ U V W : Fin 21 → (Fin 3 × Fin 3) → ℂ,
    let T := fun (a b c : Fin 3 × Fin 3) =>
      (if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then (1 : ℂ) else 0) -
      ∑ r, U r a * V r b * W r c
    (∀ a b c i j k, T a b c * T i j k = T i b c * T a j k) ∧
    (∀ a b c i j k, T a b c * T i j k = T a j c * T i b k)

private lemma applyCoefficients :
  ∀ (R : ℕ) (u v w : Fin R → Fin 3 → Fin 3 → ℂ),
    (∀ a b c d e f : Fin 3,
      ∑ r : Fin R, u r a b * v r c d * w r e f = if b = c ∧ d = e ∧ f = a then 1 else 0) →
    ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ) (i k : Fin 3),
      (A * B) i k = ∑ r : Fin R, w r k i *
        (∑ p : Fin 3 × Fin 3, u r p.1 p.2 * A p.1 p.2) *
        (∑ p : Fin 3 × Fin 3, v r p.1 p.2 * B p.1 p.2) := by
  classical
  intro R u v w h A B i k
  symm
  calc
    _ = ∑ r : Fin R, ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (u r p.1 p.2 * v r q.1 q.2 * w r k i) * (A p.1 p.2 * B q.1 q.2) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (∑ r : Fin R, u r p.1 p.2 * v r q.1 q.2 * w r k i) * (A p.1 p.2 * B q.1 q.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = (A * B) i k := by
      have selectTerm (a b c d : Fin 3) :
          (if b = c ∧ d = k ∧ i = a then (1:ℂ) else 0) * (A a b * B c d) =
          (if a = i then (if c = b then (if d = k then A a b * B c d else 0) else 0) else 0) := by
        split_ifs <;> simp_all
      simp_rw [h, selectTerm]
      simp [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_ite_irrel]

theorem main : H1 → H2 → type_of% @OMA.S_aist_rank_3x3_matrix_multiplication.main := by
  intro factor ⟨U, V, W, h₁, h₂⟩
  let T (a b c : Fin 3 × Fin 3) : ℂ :=
    (if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0) -
      ∑ r, U r a * V r b * W r c
  obtain ⟨u,v,w,h⟩ := factor T h₁ h₂
  let U' : Fin 22 → (Fin 3 × Fin 3) → ℂ := Fin.cons u U
  let V' : Fin 22 → (Fin 3 × Fin 3) → ℂ := Fin.cons v V
  let W' : Fin 22 → (Fin 3 × Fin 3) → ℂ := Fin.cons w W
  have coeff (a b c d e f : Fin 3) :
      ∑ r, U' r (a,b) * V' r (c,d) * W' r (e,f) =
      if b = c ∧ d = e ∧ f = a then 1 else 0 := by
    have hx : (if b = c ∧ d = e ∧ f = a then (1:ℂ) else 0) -
        (∑ r, U r (a,b) * V r (c,d) * W r (e,f)) = u (a,b) * v (c,d) * w (e,f) :=
      h (a,b) (c,d) (e,f)
    rw [Fin.sum_univ_succ]
    simp only [U', V', W', Fin.cons_zero, Fin.cons_succ]
    exact (sub_eq_iff_eq_add.mp hx).symm
  exact ⟨fun r a b => U' r (a,b), fun r c d => V' r (c,d), fun r i k => W' r (k,i),
    applyCoefficients 22 (fun r a b => U' r (a,b)) (fun r c d => V' r (c,d))
      (fun r e f => W' r (e,f)) coeff⟩

end OMA.R_aist_rank_3x3_matrix_multiplication_R2
