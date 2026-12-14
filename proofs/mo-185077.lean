import OMAStatements.S_mo_185077

open OMA.S_mo_185077 Finset


theorem OMA.solution : type_of% @OMA.S_mo_185077.main := by
  intro P n
  induction n with
  | zero => intro xs h; simp [goodDraws,h]
  | succ n ih =>
    intro xs h
    let S := (sums xs).toFinset
    let D : Finset ℚ := (S ×ˢ S).image fun yz => yz.1 - yz.2
    have hS : S.card ≤ 2^xs.length := by
      simpa [S,sums] using (List.toFinset_card_le (sums xs))
    have hD : D.card ≤ 4^xs.length := calc
      D.card ≤ (S ×ˢ S).card := card_image_le
      _ = S.card*S.card := card_product _ _
      _ ≤ (2^xs.length)*(2^xs.length) := Nat.mul_le_mul hS hS
      _ = 4^xs.length := by rw [← mul_pow]; rfl
    have hcnt : P.card - 4^xs.length ≤ (P \ D).card := by
      have : P.card ≤ (P \ D).card + D.card := card_le_card_sdiff_add_card
      omega
    have safe (x) (hx : x ∉ D) : (sums (x::xs)).Nodup := by
      have split : sums (x::xs) = sums xs ++ (sums xs).map (x+·) := by
        simp [sums,List.map_map,Function.comp_def]
      rw [split,List.nodup_append']
      refine ⟨h,h.map (fun _ _ eq => add_left_cancel eq),?_⟩
      intro y hy hy'
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hy'
      apply hx
      refine mem_image.mpr ⟨(y,z),mem_product.mpr ⟨?_,?_⟩,?_⟩
      · simpa [S] using hy
      · simpa [S] using hz
      · dsimp
        linarith
    let T := ∏ j ∈ range n, (P.card-4^(xs.length+(j+1)))
    rw [prod_range_succ', Nat.add_zero,goodDraws]
    change T*(P.card-4^xs.length) ≤ _
    calc
      _ ≤ T*(P \ D).card := Nat.mul_le_mul_left _ hcnt
      _ = ∑ _x ∈ P \ D, T := by simp [mul_comm]
      _ ≤ ∑ x ∈ P \ D, goodDraws P (x::xs) n := by
        apply sum_le_sum
        intro x hx
        simpa [T,add_assoc,add_comm,add_left_comm] using
          ih (x::xs) (safe x (mem_sdiff.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset

