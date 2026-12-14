import OMAStatements.S_arxiv_2512_24483

open OMA.S_arxiv_2512_24483
open scoped BigOperators

private theorem sum_deleted {n : ℕ} (ℓ : Fin n) (f : Fin n → ℝ) :
    (∑ i : {i // i ≠ ℓ}, f i.val) + f ℓ = ∑ i, f i := by
  have hu : Finset.univ.subtype (fun i : Fin n => i ≠ ℓ) = Finset.univ := by
    ext i
    simp
  rw [← hu, Finset.sum_subtype_eq_sum_filter]
  have he : Finset.univ.filter (fun i : Fin n => i ≠ ℓ) = Finset.univ.erase ℓ := by
    ext i
    simp
  rw [he]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ ℓ)

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24483.main := by
  intro n ℓ A
  have hfull : ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) →
      ∀ i j, 0 ≤ lprod A s i j := by
    intro s
    induction s with
    | zero =>
      intro h i j
      rw [lprod, Matrix.one_apply]
      split <;> norm_num
    | succ s ih =>
      intro h i j
      rw [lprod, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (h s (Nat.lt_succ_self s) i k)
          (ih (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self s))) k j)
  have hdel : ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) →
      ∀ i j, 0 ≤ lprod (fun r => del ℓ (A r)) s i j ∧
        lprod (fun r => del ℓ (A r)) s i j ≤ del ℓ (lprod A s) i j := by
    intro s
    induction s with
    | zero =>
      intro h i j
      simp only [lprod, del, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst j
        simp
      · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
        simp [hij, hv]
    | succ s ih =>
      intro h i j
      have hs : ∀ r < s, ∀ a b, 0 ≤ A r a b :=
        fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self s))
      simp only [lprod, Matrix.mul_apply, del, Matrix.submatrix_apply]
      constructor
      · exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (h s (Nat.lt_succ_self s) i.val k.val) (ih hs k j).1
      · calc
          _ ≤ ∑ k : {k : Fin n // k ≠ ℓ}, A s i.val k.val * lprod A s k.val j.val :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (ih hs k j).2 (h s (Nat.lt_succ_self s) i.val k.val)
          _ ≤ ∑ k : Fin n, A s i.val k * lprod A s k j.val := by
            have he := sum_deleted ℓ (fun k => A s i.val k * lprod A s k j.val)
            have hn := mul_nonneg (h s (Nat.lt_succ_self s) i.val ℓ) (hfull s hs ℓ j.val)
            linarith
  refine ⟨hdel, ?_⟩
  have hrow : ∀ s : ℕ, (∀ r < s, ∀ i, ∑ j, A r i j = 1) →
      ∀ i, ∑ j, lprod A s i j = 1 := by
    intro s
    induction s with
    | zero =>
      intro h i
      simp [lprod, Matrix.one_apply]
    | succ s ih =>
      intro h i
      simp only [lprod, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,
        ih (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self s))), mul_one]
      exact h s (Nat.lt_succ_self s) i
  intro B η hn hr hη i
  calc
    _ = ∑ j, lprod (fun r => del ℓ (A r)) B i j := by
      exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (hdel B hn i j).1
    _ ≤ ∑ j : {j : Fin n // j ≠ ℓ}, lprod A B i.val j.val :=
      Finset.sum_le_sum fun j _ => (hdel B hn i j).2
    _ ≤ 1 - η := by
      have he := sum_deleted ℓ (fun j => lprod A B i.val j)
      rw [hrow B hr i.val] at he
      have hh := hη i.val ℓ
      linarith
