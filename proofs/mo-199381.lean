import OMAStatements.S_mo_199381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199381.main := by
  intro x y S IsLen
  let ex : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
  let ey : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i => if i = 1 then Multiplicative.ofAdd 1 else 1)
  let φ : FreeGroup (Fin 2) → ℕ := fun g =>
    ((Multiplicative.toAdd (ex g)).natAbs + 1) / 2 + (Multiplicative.toAdd (ey g)).natAbs
  have hx1 : Multiplicative.toAdd (ex x) = 1 := by simp [ex, x]
  have hx2 : Multiplicative.toAdd (ey x) = 0 := by simp [ey, x]
  have hy1 : Multiplicative.toAdd (ex y) = 0 := by simp [ex, y]
  have hy2 : Multiplicative.toAdd (ey y) = 1 := by simp [ey, y]
  have step : ∀ s ∈ S, ∀ h, φ (s * h) ≤ φ h + 1 := by
    intro s hs h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [φ, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, hx1, hx2, hy1,
        hy2, nsmul_eq_mul, mul_one, mul_zero, mul_neg, neg_zero] <;> omega
  have lower : ∀ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s ∈ S) → φ l.prod ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp [φ]
    | cons s l ih =>
      intro hl
      simp only [List.prod_cons, List.length_cons]
      have h1 := step s (hl s (by simp)) l.prod
      have h2 := ih (fun t ht => hl t (by simp [ht]))
      omega
  have hxS : x ∈ S := by simp [S]
  have hx2S : x ^ 2 ∈ S := by simp [S]
  have hyS : y ∈ S := by simp [S]
  have memS : ∀ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s = x ∨ s = x ^ 2 ∨ s = y) →
      ∀ s ∈ l, s ∈ S := by
    intro l hl s hs
    rcases hl s hs with rfl | rfl | rfl
    · exact hxS
    · exact hx2S
    · exact hyS
  have pw : ∀ k : ℕ, (x ^ 2) ^ k = x ^ (2 * k) := fun k => (pow_mul x 2 k).symm
  refine ⟨fun k hk => ⟨⟨⟨List.replicate k (x ^ 2), ?_, ?_, by simp⟩, ?_⟩,
      ⟨⟨x :: List.replicate (k - 1) (x ^ 2), ?_, ?_, ?_⟩, ?_⟩⟩,
    fun n m => ⟨⟨⟨List.replicate n (x ^ 2) ++ x :: List.replicate m y, ?_, ?_, ?_⟩, ?_⟩,
      ⟨⟨List.replicate n (x ^ 2) ++ List.replicate m y, ?_, ?_, ?_⟩, ?_⟩⟩⟩
  · exact memS _ (fun s hs => by rw [List.eq_of_mem_replicate hs]; simp)
  · rw [List.prod_replicate, pw]
  · intro l hl hp
    have := lower l hl
    rw [hp] at this
    simp only [φ, map_pow, toAdd_pow, hx1, hx2, nsmul_eq_mul, mul_one, mul_zero, mul_neg, neg_zero] at this
    omega
  · refine memS _ (fun s hs => ?_)
    rcases List.mem_cons.mp hs with h | h
    · exact Or.inl h
    · rw [List.eq_of_mem_replicate h]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [List.prod_cons, List.prod_replicate, pw, Nat.add_sub_cancel]
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ' x (2 * j + 1), pow_succ' x (2 * j),
      inv_mul_cancel_left]
  · simp; omega
  · intro l hl hp
    have := lower l hl
    rw [hp] at this
    simp only [φ, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, hx1, hx2,
      nsmul_eq_mul, mul_one, mul_zero, mul_neg, neg_zero] at this
    omega
  · refine memS _ (fun s hs => ?_)
    rcases List.mem_append.mp hs with h | h
    · rw [List.eq_of_mem_replicate h]; simp
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · rw [List.eq_of_mem_replicate h]; simp
  · simp only [List.prod_append, List.prod_cons, List.prod_replicate, pw]
    rw [pow_succ, mul_assoc]
  · simp; ring
  · intro l hl hp
    have := lower l hl
    rw [hp] at this
    simp only [φ, map_mul, map_pow, toAdd_mul, toAdd_pow, hx1, hx2, hy1, hy2,
      nsmul_eq_mul, mul_one, mul_zero, mul_neg, neg_zero] at this
    omega
  · refine memS _ (fun s hs => ?_)
    rcases List.mem_append.mp hs with h | h
    · rw [List.eq_of_mem_replicate h]; simp
    · rw [List.eq_of_mem_replicate h]; simp
  · simp only [List.prod_append, List.prod_replicate, pw]
    rw [pow_succ' x (2 * n), ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  · simp
  · intro l hl hp
    have := lower l hl
    rw [hp] at this
    simp only [φ, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, hx1, hx2, hy1,
      hy2, nsmul_eq_mul, mul_one, mul_zero, mul_neg, neg_zero] at this
    omega
