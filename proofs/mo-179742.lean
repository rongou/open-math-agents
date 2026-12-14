import OMAStatements.S_mo_179742

open OMA.S_mo_179742

private theorem sq_tri (m : ℕ) : (2*m+1)^2 = 8*tri m+1 := by
  have h : m*(m+1)%2 = 0 := by
    rw [Nat.mul_mod]
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm with hm | hm
    · simp [hm]
    · have hn : (m+1)%2 = 0 := by omega
      simp [hn]
  have h' := Nat.mod_add_div (m*(m+1)) 2
  unfold tri
  rw [h, zero_add] at h'
  calc
    (2*m+1)^2 = 4*(m*(m+1))+1 := by ring
    _ = 8*(m*(m+1)/2)+1 := by omega

private theorem sum_sq (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (2*f i+1)^2) = 8*(∑ i, tri (f i))+k := by
  simp only [sq_tri, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_179742.main := by
  intro n k
  let e : TriRep n k ≃ OddRep n k :=
    { toFun := fun f => ⟨fun i => 2*f.val i+1, fun i => ⟨f.val i, rfl⟩, by
        rw [sum_sq, f.property]⟩
      invFun := fun g => ⟨fun i => g.val i / 2, by
        have hg (i : Fin k) : 2*(g.val i/2)+1 = g.val i := by
          obtain ⟨m, hm⟩ := g.property.1 i
          rw [hm]
          omega
        have hs := sum_sq k (fun i => g.val i / 2)
        simp only [hg] at hs
        have ht : (∑ i, (g.val i)^2) = 8*n+k := g.property.2
        change (∑ i, tri (g.val i / 2)) = n
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (Nat.add_right_cancel (hs.symm.trans ht))⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        change (2*f.val i+1)/2 = f.val i
        omega
      right_inv := by
        intro g
        apply Subtype.ext
        funext i
        change 2*(g.val i/2)+1 = g.val i
        obtain ⟨m, hm⟩ := g.property.1 i
        rw [hm]
        omega }
  exact ⟨⟨e⟩, Nat.card_congr e⟩
