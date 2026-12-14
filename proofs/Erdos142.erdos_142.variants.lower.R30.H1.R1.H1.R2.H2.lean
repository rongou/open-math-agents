import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2.H2 := by
  classical
  intro N hN T f hf
  let pos := fun x : ℕ => (if x < N then x else x - N) + 1
  let tag := fun x : ℕ => if x < N then 0 else 1
  let g := fun x : ℕ => 2 * f (pos x) + tag x
  have bounds (x : ℕ) (hx : x < 2*N) : pos x ∈ Finset.Icc 1 N := by
    simp only [pos, Finset.mem_Icc]
    split <;> omega
  refine ⟨(T.image (fun c => 2*c)) ∪ (T.image (fun c => 2*c+1)), g, ?_, ?_, ?_⟩
  · calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = _ := by omega
  · intro x hx
    have hm := hf _ (bounds x hx)
    by_cases hl : x < N
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨_, hm, by simp [g, tag, hl]⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_, hm, by simp [g, tag, hl]⟩
  intro k b s hk hs hsN run
  let r := fun j : ℕ => (b+j*s) % (2*N)
  let p := fun j : ℕ => pos (r j)
  have rb (j : ℕ) : r j < 2*N := Nat.mod_lt _ (by omega)
  have info (j : ℕ) (hj : j < k) :
      (r j < N ↔ r 0 < N) ∧ f (p j) = f (p 0) := by
    have he : g (r j) = g (r 0) := by simpa [r] using run j hj
    change 2 * f (p j) + tag (r j) = 2 * f (p 0) + tag (r 0) at he
    dsimp only [tag] at he
    split at he <;> split at he <;> omega
  have step (j : ℕ) (hj : j+1 < k) :
      (if s < N then p (j+1) = p j + s else p j = p (j+1) + (2*N-s)) := by
    have hhalf := (info j (by omega)).1.trans (info (j+1) hj).1.symm
    have recEq : r (j+1) = (r j+s) % (2*N) := by
      simp only [r, Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
    have cases' : r (j+1) = r j+s ∨ 2*N ≤ r j+s ∧ r (j+1) = r j+s-2*N := by
      by_cases h : r j+s < 2*N
      · exact Or.inl (recEq.trans (Nat.mod_eq_of_lt h))
      · rw [recEq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := rb j; omega)]
        exact Or.inr ⟨by omega, rfl⟩
    have hcur := rb j
    have hnext := rb (j+1)
    by_cases ha : r j < N <;> by_cases hb : r (j+1) < N <;> by_cases hc : s < N <;>
      simp only [p, pos, ha, hb, hc, if_true, if_false] <;> omega
  have build (q : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
      (inc : ∀ j, j+1 < k → q (j+1) = q j + d)
      (valid : ∀ j < k, q j ∈ Finset.Icc 1 N ∧ f (q j) = f (p 0)) :
      ∃ a d c : ℕ, 0 < d ∧ ∀ j < k, a+j*d ∈ Finset.Icc 1 N ∧ f (a+j*d) = c := by
    refine ⟨q 0, d, f (p 0), hd, ?_⟩
    intro j hj
    have form : q j = q 0+j*d := by
      induction j with
      | zero => simp
      | succ j ih => rw [inc j hj, ih (by omega), Nat.succ_mul, Nat.add_assoc]
    exact form ▸ valid j hj
  by_cases h : s < N
  · refine build p s hs ?_ ?_
    · intro j hj
      simpa [h] using step j hj
    · intro j hj
      exact ⟨bounds _ (rb j), (info j hj).2⟩
  · refine build (fun j => p (k-1-j)) (2*N-s) (by omega) ?_ ?_
    · intro j hj
      have he := step (k-1-(j+1)) (by omega)
      have e : k-1-(j+1)+1 = k-1-j := by omega
      simpa [h, e] using he
    · intro j hj
      exact ⟨bounds _ (rb _), (info _ (by omega)).2⟩
