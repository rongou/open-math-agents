import OMAStatements.S_mo_224710

open OMA.S_mo_224710

theorem OMA.solution : type_of% @OMA.S_mo_224710.main := by
  classical
  intro a b m ha hb hcop _ _ hbound
  let h := min a b
  let D := (Finset.range (min h (m/a) + 1)).sigma
    fun x => Finset.range (min h ((m-a*x)/b) + 1)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => a*p.1+b*p.2
  have M (x y : ℕ) : (⟨x,y⟩ : Σ _ : ℕ, ℕ) ∈ D ↔
      x ≤ h ∧ y ≤ h ∧ a*x+b*y ≤ m := by
    simp only [D, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, le_min_iff,
      Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le hb, Nat.mul_comm x a, Nat.mul_comm y b]
    omega
  have s (x y : ℕ) (hp : (⟨x,y⟩ : Σ _ : ℕ, ℕ) ∈ D) : x < b := by
    have hv := (M x y).1 hp
    by_contra! hn
    have := Nat.mul_le_mul_left a hn
    omega
  have j : Set.InjOn f (↑D) := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
    have hmod : a*x ≡ a*z [MOD b] := by
      simpa [f, Nat.ModEq, Nat.add_mod] using congrArg (· % b) he
    have heq : x = z :=
      (Nat.ModEq.cancel_left_of_coprime hcop.symm hmod).eq_of_lt_of_lt (s x y hx) (s z w hz)
    subst z
    simpa using Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
  have E : insert 0 (represented a b m) = D.image f := by
    ext t
    simp only [represented, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨⟨_,h2⟩,x,y,hx,hy,rfl⟩)
      · exact ⟨⟨0,0⟩,(M 0 0).2 (by simp),by simp [f]⟩
      · exact ⟨⟨x,y⟩,(M x y).2 ⟨hx,hy,h2⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      obtain ⟨hx,hy,hm⟩ := (M x y).1 hxy
      by_cases h0 : f ⟨x,y⟩ = 0
      · simp [h0]
      · right
        exact ⟨⟨by omega,hm⟩,x,y,hx,hy,rfl⟩
  have h0 : (insert 0 (represented a b m)).card = (represented a b m).card + 1 :=
    Finset.card_insert_of_notMem (by simp [represented])
  rw [← h0, E, Finset.card_image_of_injOn j]
  simp [D, Finset.card_sigma, h]
