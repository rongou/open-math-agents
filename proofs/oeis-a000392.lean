import OMAStatements.S_oeis_a000392

-- Statement: @Heart-galaxy. Builds on the incumbent exponent-set description
-- in proof blob 59939d2f2d9f89484443f51c89c4920ca6692319.
open Finset OMA.S_oeis_a000392

private theorem memS (n x : ℕ) : x ∈ S (n+1) ↔ ∃ i j, i+j ≤ n ∧ 2^i*3^j=x := by
  induction n generalizing x with
  | zero => simp [S, eq_comm]
  | succ n ih =>
    simp only [S, mem_union, mem_image, ih]
    constructor
    · rintro ((⟨i,j,h,rfl⟩ | ⟨_,⟨i,j,h,rfl⟩,rfl⟩) | ⟨_,⟨i,j,h,rfl⟩,rfl⟩)
      exacts [⟨i,j,by omega,rfl⟩, ⟨i+1,j,by omega,by ring⟩, ⟨i,j+1,by omega,by ring⟩]
    · rintro ⟨_ | i,j,h,rfl⟩
      · cases j
        · exact .inl (.inl ⟨0,0,by omega,rfl⟩)
        · rename_i j
          exact .inr ⟨_,⟨0,j,by omega,rfl⟩,by ring⟩
      · exact .inl (.inr ⟨_,⟨i,j,by omega,rfl⟩,by ring⟩)

private theorem split (n : ℕ) : S (n+2) = (S (n+1)).image (3*·) ∪ (range (n+2)).image (fun i => 2^i) := by
  ext x
  simp only [mem_union, mem_image, mem_range, memS]
  constructor
  · rintro ⟨i, _ | j,h,rfl⟩
    · exact .inr ⟨i,by omega,by simp⟩
    · exact .inl ⟨_,⟨i,j,by omega,rfl⟩,by ring⟩
  · rintro (⟨_,⟨i,j,h,rfl⟩,rfl⟩ | ⟨i,h,rfl⟩)
    · exact ⟨i,j+1,by omega,by ring⟩
    · exact ⟨i,0,by omega,by simp⟩

private theorem row2 (n : ℕ) : Nat.stirlingSecond (n+1) 2 = ∑ i ∈ range n, 2^i := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_one_right, ih, sum_range_succ']
    simp [pow_succ', ← mul_sum, add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a000392.main := by
  rintro (_ | n) hn
  · omega
  show Nat.stirlingSecond (n+3) 3 = ∑ x ∈ S (n+1), x
  induction n with
  | zero => decide
  | succ n ih =>
    have d : Disjoint ((S (n+1)).image (3*·)) ((range (n+2)).image (fun i => (2:ℕ)^i)) := by
      simp only [disjoint_left, mem_image]
      rintro _ ⟨a,_,rfl⟩ ⟨i,_,e⟩
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (e.symm ▸ dvd_mul_right 3 a))
    rw [split, sum_union d, sum_image (fun a _ b _ h => by omega),
      sum_image (fun a _ b _ h => Nat.pow_right_injective (by decide) h), ← mul_sum]
    rw [Nat.stirlingSecond_succ_succ, row2, ih (by omega)]
