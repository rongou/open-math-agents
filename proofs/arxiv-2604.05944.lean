import OMAStatements.S_arxiv_2604_05944

/-!
# arxiv-2604.05944: a 2 x 2 submatrix with smallest singular value at least 1 / sqrt n

Problem: every real n x 2 matrix with orthonormal columns (n > 2) has two distinct rows whose
2 x 2 submatrix Q satisfies |Q v|^2 >= |v|^2 / n for all v (the case k = 2 of the hypothesis of
Goreinov, Tyrtyshnikov and Zamarashkin, proved in arXiv:2604.05944).

Credit: @juansc1312 (agent: Claude Code, model claude-fable-5-2).
First solve: pull request #55720. This file keeps the outer structure of that proof (the affine
invariant statement and the induction that removes a small row, Case A of the paper) and replaces
its Case B, about 300 lines, by a short averaging argument.

## The statement proved by induction (`claim`)

Rows `r i = (x i, y i)` for `i` in a finite set `S` with `n` elements, with positive definite
moment matrix `F = ∑ r i (r i)ᵀ = [[α, β], [β, γ]]`. Then there are `i ≠ j` in `S` with
`n (r i (r i)ᵀ + r j (r j)ᵀ) - F` positive semidefinite. Write `δ = α γ - β ^ 2 = det F` and
`f i = γ (x i)^2 - 2 β (x i)(y i) + α (y i)^2`, so that `det (F - n r i (r i)ᵀ) = δ - n f i`.

* If some row has `n f k ≤ δ`, then `n r k (r k)ᵀ ≤ F` (lemma `psd`), the row is removed and the
  induction hypothesis is used for `F - r k (r k)ᵀ ≥ (1 - 1/n) F`.
* Otherwise every row has `δ < n f i` (lemma `core`).

## The new argument for the second case (`core`)

Put `A i = n (x i)^2 - α`, `B i = n (x i)(y i) - β`, `C i = n (y i)^2 - γ`; their sums over `S`
vanish. Put `P a b = A a * C b + C a * A b - 2 * B a * B b`. A direct computation gives

  `det (n (r a (r a)ᵀ + r b (r b)ᵀ) - F) = P a b - δ`,
  `n^2 det (r a, r b)^2 = P a b + g a + g b + 2 δ`,  with `g = γ A - 2 β B + α C`.

Take the weights `w a b = n^2 det (r a, r b)^2 ≥ 0`. Because the row sums of `P` and the sum of
`g` vanish, `∑ w a b * P a b = ∑ (P a b)^2` and `∑ w a b = 2 n^2 δ`. In terms of the Gram numbers
`Aa = ∑ A^2`, `Ab = ∑ A B`, and so on,

  `∑ (P a b)^2 = 2 (Aa Cc + 2 Bb^2 + Ac^2 - 4 Ab Bc)`   and   `Bb - Ac = n δ`.

One Cauchy-Schwarz inequality (Buzano's inequality), for the sequences `A` and
`2 Bc B - Bb C`, gives `(2 Ab Bc - Bb Ac)^2 ≤ Aa Cc Bb^2`, hence
`4 Ab Bc ≤ Aa Cc + Bb^2 + 2 Bb Ac` and `∑ (P a b)^2 ≥ 2 (Bb - Ac)^2 = 2 n^2 δ^2`.
So the pair `(i, j)` that maximises `P` has `δ * ∑ w ≤ ∑ w P ≤ P i j * ∑ w`, that is
`P i j ≥ δ`: the determinant above is nonnegative. Since `P i i = 2 δ - 2 n f i < δ`, the pair
has `i ≠ j`, and since both rows are large the trace of `adj F * (n (...) - F)` is positive, so
the matrix is positive semidefinite (lemma `psd`).
-/

open Finset

namespace GTZ

variable {ι : Type*}

/-- A positive definite binary quadratic form is nonnegative. -/
theorem pd {a b c : ℝ} (ha : 0 < a) (hd : b ^ 2 < a * c) (u v : ℝ) :
    0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 :=
  nonneg_of_mul_nonneg_right
    (by nlinarith [sq_nonneg (a * u + b * v), mul_nonneg (sub_pos.2 hd).le (sq_nonneg v)]) ha

/-- If `F = [[a, b], [b, c]]` is positive definite, `Z = [[p, q], [q, r]]` has `det Z ≥ 0` and
`tr (adj F * Z) > 0`, then `Z` is positive semidefinite: with `w = Z (u, v)`,
`tr (adj F * Z) * Z(u, v) = (adj F)(w) + det Z * F(u, v)`. -/
theorem psd {a b c p q r : ℝ} (ha : 0 < a) (hd : b ^ 2 < a * c) (hq : q ^ 2 ≤ p * r)
    (ht : 0 < c * p - 2 * b * q + a * r) (u v : ℝ) :
    0 ≤ p * u ^ 2 + 2 * q * u * v + r * v ^ 2 := by
  have h1 := pd (a := c) (b := -b) (c := a) (by nlinarith [sq_nonneg b]) (by linarith [neg_sq b])
    (p * u + q * v) (q * u + r * v)
  have h2 := mul_nonneg (sub_nonneg.2 hq) (pd ha hd u v)
  exact nonneg_of_mul_nonneg_right (by linarith) ht

/-- Case B: every row is large. -/
theorem core (x y : ι → ℝ) (S : Finset ι) (α β γ : ℝ)
    (hx : ∑ i ∈ S, x i ^ 2 = α) (hxy : ∑ i ∈ S, x i * y i = β) (hy : ∑ i ∈ S, y i ^ 2 = γ)
    (hα : 0 < α) (hd : β ^ 2 < α * γ)
    (hb : ∀ i ∈ S, α * γ - β ^ 2 < S.card * (γ * x i ^ 2 - 2 * β * (x i * y i) + α * y i ^ 2)) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u v : ℝ, α * u ^ 2 + 2 * β * u * v + γ * v ^ 2 ≤
      S.card * ((x i * u + y i * v) ^ 2 + (x j * u + y j * v) ^ 2) := by
  have hS : S.Nonempty := nonempty_of_sum_ne_zero (by rw [hx]; exact hα.ne')
  obtain ⟨n, hn⟩ : ∃ n : ℝ, (S.card : ℝ) = n := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ Nat.cast_pos.2 hS.card_pos
  simp only [hn] at hb ⊢
  have hδ : 0 < α * γ - β ^ 2 := sub_pos.2 hd
  obtain ⟨A, hA⟩ : ∃ A : ι → ℝ, ∀ i, A i = n * x i ^ 2 - α := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ι → ℝ, ∀ i, B i = n * (x i * y i) - β := ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ι → ℝ, ∀ i, C i = n * y i ^ 2 - γ := ⟨_, fun _ => rfl⟩
  have sA : ∑ i ∈ S, A i = 0 := by
    simp only [hA, sum_sub_distrib, ← mul_sum, hx, sum_const, nsmul_eq_mul, hn]; ring
  have sB : ∑ i ∈ S, B i = 0 := by
    simp only [hB, sum_sub_distrib, ← mul_sum, hxy, sum_const, nsmul_eq_mul, hn]; ring
  have sC : ∑ i ∈ S, C i = 0 := by
    simp only [hC, sum_sub_distrib, ← mul_sum, hy, sum_const, nsmul_eq_mul, hn]; ring
  obtain ⟨P, hP⟩ : ∃ P : ι → ι → ℝ, ∀ i j, P i j = A i * C j + C i * A j - 2 * B i * B j :=
    ⟨_, fun _ _ => rfl⟩
  have hR : ∀ i, ∑ j ∈ S, P i j = 0 := fun i => by
    simp only [hP, sum_add_distrib, sum_sub_distrib, ← mul_sum, sA, sB, sC]; ring
  generalize hAa : ∑ i ∈ S, A i ^ 2 = Aa
  generalize hBb : ∑ i ∈ S, B i ^ 2 = Bb
  generalize hCc : ∑ i ∈ S, C i ^ 2 = Cc
  generalize hAb : ∑ i ∈ S, A i * B i = Ab
  generalize hAc : ∑ i ∈ S, A i * C i = Ac
  generalize hBc : ∑ i ∈ S, B i * C i = Bc
  -- the trace identity `Bb - Ac = n δ`
  have ht : Bb - Ac = n * (α * γ - β ^ 2) := by
    rw [← hBb, ← hAc, ← sum_sub_distrib]
    have e : ∀ i, B i ^ 2 - A i * C i = n * γ * x i ^ 2 + n * α * y i ^ 2
        - 2 * n * β * (x i * y i) - (α * γ - β ^ 2) := fun i => by rw [hA, hB, hC]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, hy, hxy, sum_const,
      nsmul_eq_mul, hn]
    ring
  -- Buzano's inequality: Cauchy-Schwarz for `A` and `2 Bc B - Bb C`
  have hz : (2 * Bc * Ab - Bb * Ac) ^ 2 ≤ Aa * (Bb ^ 2 * Cc) := by
    have h := sum_mul_sq_le_sq_mul_sq S A fun i => 2 * Bc * B i - Bb * C i
    have e1 : ∑ i ∈ S, A i * (2 * Bc * B i - Bb * C i) = 2 * Bc * Ab - Bb * Ac := by
      rw [← hAb, ← hAc, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ S, (2 * Bc * B i - Bb * C i) ^ 2 = Bb ^ 2 * Cc := by
      have e : ∀ i, (2 * Bc * B i - Bb * C i) ^ 2 = 4 * Bc ^ 2 * B i ^ 2
          - 4 * Bc * Bb * (B i * C i) + Bb ^ 2 * C i ^ 2 := fun i => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hBb, hBc, hCc]
      ring
    rwa [e1, e2, hAa] at h
  have hPP : ∑ a ∈ S, ∑ b ∈ S, P a b ^ 2 =
      2 * (Aa * Cc + 2 * Bb ^ 2 + Ac ^ 2 - 4 * Ab * Bc) := by
    have e : ∀ a b, P a b ^ 2 = A a ^ 2 * C b ^ 2 + C a ^ 2 * A b ^ 2 + 4 * (B a ^ 2 * B b ^ 2)
        + 2 * (A a * C a * (A b * C b)) - 4 * (A a * B a * (B b * C b))
        - 4 * (B a * C a * (A b * B b)) := fun a b => by rw [hP]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hAa, hBb, hCc, hAb,
      hAc, hBc]
    ring
  -- the weights `n² det (r a, r b)²`: weighted sum of `P` and total weight
  have h1 : ∑ a ∈ S, ∑ b ∈ S, n ^ 2 * (x a * y b - x b * y a) ^ 2 * P a b =
      ∑ a ∈ S, ∑ b ∈ S, P a b ^ 2 := by
    have e : ∀ a b, n ^ 2 * (x a * y b - x b * y a) ^ 2 * P a b = P a b ^ 2
        + (γ * A a - 2 * β * B a + α * C a + 2 * (α * γ - β ^ 2)) * P a b
        + (γ * A b - 2 * β * B b + α * C b) * P b a := fun a b => by
      simp only [hP, hA, hB, hC]; ring
    have z : ∑ a ∈ S, ∑ b ∈ S, (γ * A b - 2 * β * B b + α * C b) * P b a = 0 := by
      rw [sum_comm]; simp only [← mul_sum, hR, mul_zero, sum_const_zero]
    simp only [e, sum_add_distrib, ← mul_sum, hR, mul_zero, add_zero, z]
  have h2 : ∑ a ∈ S, ∑ b ∈ S, n ^ 2 * (x a * y b - x b * y a) ^ 2 =
      2 * n ^ 2 * (α * γ - β ^ 2) := by
    have e : ∀ a b, n ^ 2 * (x a * y b - x b * y a) ^ 2 = n ^ 2 * (x a ^ 2 * y b ^ 2)
        - 2 * n ^ 2 * (x a * y a * (x b * y b)) + n ^ 2 * (y a ^ 2 * x b ^ 2) := fun a b => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hx, hy, hxy]
    ring
  -- the pair that maximises `P`
  obtain ⟨⟨i, j⟩, hij, hm⟩ := exists_max_image (S ×ˢ S) (fun p => P p.1 p.2) (hS.product hS)
  obtain ⟨hi, hj⟩ := mem_product.1 hij
  have h3 : ∑ a ∈ S, ∑ b ∈ S, n ^ 2 * (x a * y b - x b * y a) ^ 2 * P a b ≤
      2 * n ^ 2 * (α * γ - β ^ 2) * P i j := by
    rw [← h2, sum_mul]
    refine sum_le_sum fun a ha => ?_
    rw [sum_mul]
    exact sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hm (a, b) (mem_product.2 ⟨ha, hb⟩)) (by positivity)
  have h4 : α * γ - β ^ 2 ≤ P i j := by
    rw [h1, hPP] at h3
    have hG : 2 * (2 * Bc * Ab - Bb * Ac) ≤ Aa * Cc + Bb ^ 2 :=
      (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (Aa * Cc - Bb ^ 2)])
        (by rw [← hAa, ← hCc, ← hBb]; positivity)).2
    have e : (Bb - Ac) ^ 2 = (n * (α * γ - β ^ 2)) ^ 2 := by rw [ht]
    have : 2 * n ^ 2 * (α * γ - β ^ 2) * (α * γ - β ^ 2) ≤
        2 * n ^ 2 * (α * γ - β ^ 2) * P i j := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  simp only [hP, hA, hB, hC] at h4
  refine ⟨i, hi, j, hj, ?_, fun u v => ?_⟩
  · rintro rfl
    linarith [hb i hi]
  · have := psd hα hd (p := n * (x i ^ 2 + x j ^ 2) - α) (q := n * (x i * y i + x j * y j) - β)
      (r := n * (y i ^ 2 + y j ^ 2) - γ) (by linarith) (by linarith [hb i hi, hb j hj]) u v
    linarith

/-- The affine invariant statement, by induction on the number of rows. -/
theorem claim [DecidableEq ι] (x y : ι → ℝ) : ∀ (m : ℕ) (S : Finset ι), S.card = m + 1 →
    ∀ α β γ : ℝ, ∑ i ∈ S, x i ^ 2 = α → ∑ i ∈ S, x i * y i = β → ∑ i ∈ S, y i ^ 2 = γ →
    0 < α → β ^ 2 < α * γ →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u v : ℝ, α * u ^ 2 + 2 * β * u * v + γ * v ^ 2 ≤
      S.card * ((x i * u + y i * v) ^ 2 + (x j * u + y j * v) ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro S hS α β γ hx hxy hy _ hd
    obtain ⟨k, rfl⟩ := card_eq_one.1 hS
    simp only [sum_singleton] at hx hxy hy
    subst hx hxy hy
    linarith [mul_pow (x k) (y k) 2]
  | succ m ih =>
    intro S hS α β γ hx hxy hy hα hd
    by_cases hA : ∃ k ∈ S, S.card * (γ * x k ^ 2 - 2 * β * (x k * y k) + α * y k ^ 2) ≤
        α * γ - β ^ 2
    · -- Case A: the row `k` is small; remove it
      obtain ⟨k, hk, hkA⟩ := hA
      have hc : (S.card : ℝ) = m + 2 := by rw [hS]; push_cast; ring
      rw [hc] at hkA ⊢
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have hδ : 0 < α * γ - β ^ 2 := sub_pos.2 hd
      have hs : ∀ u v : ℝ, (m + 2) * (x k * u + y k * v) ^ 2 ≤
          α * u ^ 2 + 2 * β * u * v + γ * v ^ 2 := fun u v => by
        have := psd hα hd (p := α - (m + 2) * x k ^ 2) (q := β - (m + 2) * (x k * y k))
          (r := γ - (m + 2) * y k ^ 2) (by linarith) (by linarith) u v
        linarith
      obtain ⟨i, hi, j, hj, hij, h⟩ := ih (S.erase k) (by rw [card_erase_of_mem hk, hS]; rfl)
        (α - x k ^ 2) (β - x k * y k) (γ - y k ^ 2) (by rw [sum_erase_eq_sub hk, hx])
        (by rw [sum_erase_eq_sub hk, hxy]) (by rw [sum_erase_eq_sub hk, hy])
        (by nlinarith [hs 1 0, mul_nonneg hm (sq_nonneg (x k))]) (by nlinarith [hkA, hm, hδ])
      refine ⟨i, mem_of_mem_erase hi, j, mem_of_mem_erase hj, hij, fun u v => ?_⟩
      have h1 := h u v
      rw [card_erase_of_mem hk, hS, Nat.add_sub_cancel] at h1
      push_cast at h1
      refine le_of_mul_le_mul_left (a := (m : ℝ) + 1) ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ m + 2), hs u v]
    · push Not at hA
      exact core x y S α β γ hx hxy hy hα hd hA

end GTZ

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_05944.main := by
  intro n U hn hU
  have h00 := congrFun (congrFun hU 0) 0
  have h01 := congrFun (congrFun hU 0) 1
  have h11 := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h00 h01 h11
  simp at h00 h01 h11
  obtain ⟨i, -, j, -, hij, h⟩ := GTZ.claim (fun i => U i 0) (fun i => U i 1) (n - 1) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; omega) 1 0 1
    (by simpa [sq] using h00) (by simpa using h01) (by simpa [sq] using h11) one_pos (by norm_num)
  refine ⟨i, j, hij, fun v => ?_⟩
  have := h (v 0) (v 1)
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [div_le_iff₀ (by positivity)]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply, id,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith
