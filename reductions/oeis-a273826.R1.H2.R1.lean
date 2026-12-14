import OMAReductions.R_oeis_a273826_R1

/-! Split the open tail by whether a representation with fourth root zero exists. -/

namespace OMA.R_oeis_a273826_R1_H2_R1

open OMA.S_oeis_a273826

private theorem int_le_sq (x : ℤ) : x ≤ x^2 ∧ -x ≤ x^2 := by
  rcases le_or_gt x (0 : ℤ) with h | h <;> constructor <;> nlinarith

private theorem finite (n : ℕ) :
    {t : ℕ × ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)))).subset
  rintro ⟨x, y, z, w⟩ ⟨-, -, norm⟩
  have hx := int_le_sq (x : ℤ)
  have hy := int_le_sq (y : ℤ)
  have hz := int_le_sq z
  have hw := int_le_sq w
  have := sq_nonneg (x : ℤ)
  have := sq_nonneg (y : ℤ)
  have := sq_nonneg z
  have := sq_nonneg w
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (x : ℤ) ≤ n := by linarith
    exact_mod_cast this
  · have : (y : ℤ) ≤ n := by linarith
    exact_mod_cast this
  all_goals linarith

private theorem zeroP {n x y : ℕ} {z w : ℤ} (hx : 0 < x)
    (cross : (x : ℤ)*y + (y : ℤ)*z + z*w = 0)
    (norm : (x : ℤ)^2 + (y : ℤ)^2 + z^2 + w^2 = n) : P n x y z w := by
  exact ⟨hx, ⟨0, by simpa using cross⟩, norm⟩

private theorem one_lt_of_two {n x y X Y : ℕ} {z w Z W : ℤ}
    (first : P n x y z w) (second : P n X Y Z W)
    (different : (x,y,z,w) ≠ (X,Y,Z,W)) : 1 < a n := by
  unfold a
  exact (Set.one_lt_ncard (finite n)).2 ⟨(x,y,z,w), first, (X,Y,Z,W), second, different⟩

private theorem zero_with_nonzero_last_two {n x y : ℕ} {z w : ℤ} (hx : 0 < x)
    (hz : z ≠ 0) (hw : w ≠ 0)
    (cross : (x : ℤ)*y + (y : ℤ)*z + z*w = 0)
    (norm : (x : ℤ)^2 + (y : ℤ)^2 + z^2 + w^2 = n) : 1 < a n := by
  have many {X Y : ℕ} {Z W : ℤ} (candidate : P n X Y Z W)
      (different : (x,y,z,w) ≠ (X,Y,Z,W)) : 1 < a n :=
    one_lt_of_two (zeroP hx cross norm) candidate different
  let sw : ℤ := if w < 0 then -1 else 1
  let sz : ℤ := if z < 0 then -1 else 1
  have sw2 : sw^2 = 1 := by dsimp [sw]; split <;> norm_num
  have sz2 : sz^2 = 1 := by dsimp [sz]; split <;> norm_num
  have castw : (w.natAbs : ℤ) = sw*w := by
    dsimp [sw]
    split <;> omega
  have castz : (z.natAbs : ℤ) = sz*z := by
    dsimp [sz]
    split <;> omega
  have rev_cross : (w.natAbs : ℤ)*z.natAbs + (z.natAbs : ℤ)*(sw*y) +
      (sw*y)*(sz*x) = 0 := by
    rw [castw, castz]
    linear_combination (sw*sz)*cross
  have rev_norm : (w.natAbs : ℤ)^2 + (z.natAbs : ℤ)^2 + (sw*y)^2 + (sz*x)^2 = n := by
    rw [castw, castz]
    simp only [mul_pow, sw2, sz2, one_mul]
    linear_combination norm
  by_cases distinct : (x,y,z,w) ≠ (w.natAbs,z.natAbs,sw*y,sz*x)
  · exact many (zeroP (Int.natAbs_pos.mpr hw) rev_cross rev_norm) distinct
  have fixed := not_ne_iff.mp distinct
  have fixed_y : y = z.natAbs := congrArg (fun t : ℕ × ℕ × ℤ × ℤ => t.2.1) fixed
  have fixed_z : z = sw*y := congrArg (fun t : ℕ × ℕ × ℤ × ℤ => t.2.2.1) fixed
  have fixed_w : w = sz*x := congrArg (fun t : ℕ × ℕ × ℤ × ℤ => t.2.2.2) fixed
  have hy : y ≠ 0 := fixed_y ▸ (ne_of_gt (Int.natAbs_pos.mpr hz))
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have hy' : (0 : ℤ) < y := by exact_mod_cast (Nat.pos_of_ne_zero hy)
  by_cases hsz : z < 0
  · have wneg : w = -(x : ℤ) := by simpa [sz, hsz] using fixed_w
    have zneg : z = -(y : ℤ) := by simpa [sw, show w < 0 by omega] using fixed_z
    rw [wneg, zneg] at norm cross
    have factor : (y : ℤ)*(2*x-y) = 0 := by linear_combination cross
    have two := (mul_eq_zero.mp factor).resolve_left hy'.ne'
    have alt_norm : (x : ℤ)^2 + (0 : ℤ)^2 + (3*(x : ℤ))^2 + (0 : ℤ)^2 = n := by
      rw [show (y : ℤ) = 2 * x by omega] at norm
      nlinarith
    apply many (zeroP (y := 0) (z := 3*(x : ℤ)) (w := 0) hx (by norm_num) alt_norm)
    intro equ
    exact hy (congrArg (fun t : ℕ × ℕ × ℤ × ℤ => t.2.1) equ)
  · have wpos : w = (x : ℤ) := by simpa [sz, hsz] using fixed_w
    have zpos : z = (y : ℤ) := by simpa [sw, show ¬ w < 0 by omega] using fixed_z
    rw [wpos, zpos] at cross
    nlinarith only [cross, mul_pos hx' hy', sq_nonneg (y : ℤ)]

private theorem zero_forces_two_or_binary {n x y : ℕ} {z w : ℤ} (hx : 0 < x)
    (cross : (x : ℤ)*y + (y : ℤ)*z + z*w = 0)
    (norm : (x : ℤ)^2 + (y : ℤ)^2 + z^2 + w^2 = n) :
    1 < a n ∨ n = x^2 ∨ n = 2*x^2 + y^2 := by
  have many {X Y : ℕ} {Z W : ℤ} (candidate : P n X Y Z W)
      (different : (x,y,z,w) ≠ (X,Y,Z,W)) : 1 < a n :=
    one_lt_of_two (zeroP hx cross norm) candidate different
  by_cases hz : z = 0
  · subst z
    have hy : y = 0 := by
      have hx' : (0 : ℤ) < x := by exact_mod_cast hx
      have : (x : ℤ) * y = 0 := by simpa using cross
      have : (y : ℤ) = 0 := (mul_eq_zero.mp this).resolve_left hx'.ne'
      exact_mod_cast this
    subst y
    by_cases hw : w = 0
    · subst w
      right
      left
      have : (x : ℤ)^2 = n := by simpa using norm
      exact_mod_cast this.symm
    · left
      apply many (zeroP (y := 0) (z := 0) (w := -w) hx (by norm_num) (by nlinarith [norm]))
      intro equ
      have := congrArg (fun t : ℕ × ℕ × ℤ × ℤ => t.2.2.2) equ
      change w = -w at this
      omega
  by_cases hw : w = 0
  · subst w
    by_cases hy : y = 0
    · subst y
      left
      apply many (zeroP (y := 0) (z := -z) (w := 0) hx (by norm_num) (by nlinarith [norm]))
      intro equ
      have := congrArg (fun t : ℕ × ℕ × ℤ × ℤ => t.2.2.1) equ
      change z = -z at this
      omega
    · right
      right
      have factor : (y : ℤ) * (x+z) = 0 := by linear_combination cross
      have hy' : (y : ℤ) ≠ 0 := by exact_mod_cast hy
      have h := (mul_eq_zero.mp factor).resolve_left hy'
      have hn : (n : ℤ) = 2*(x : ℤ)^2 + (y : ℤ)^2 := by
        rw [show z = -(x : ℤ) by omega] at norm
        nlinarith
      exact_mod_cast hn
  exact Or.inl (zero_with_nonzero_last_two hx hz hw cross norm)

/-- If the fourth power cannot be zero, find a representation and classify possible uniqueness. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n →
  (∀ x y : ℕ, ∀ z w : ℤ, 0 < x →
    (x : ℤ)^2 + (y : ℤ)^2 + z^2 + w^2 = n →
    (x : ℤ)*y + (y : ℤ)*z + z*w ≠ 0) →
  (0 < a n ∧ (a n = 1 → ∃ k m : ℕ,
    m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧ n = 16^k*m))

/-- A unique zero-power representation forces one of two binary shapes. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  (∃ x y : ℕ, 0 < x ∧ (n = x^2 ∨ n = 2*x^2 + y^2)) →
  a n = 1 → ∃ k m : ℕ,
    m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧ n = 16^k*m

theorem main : H1 → H2 → OMA.R_oeis_a273826_R1.H2 := by
  intro absent binary n hn
  by_cases zero : ∃ x y : ℕ, ∃ z w : ℤ, 0 < x ∧
      (x : ℤ)^2 + (y : ℤ)^2 + z^2 + w^2 = n ∧ (x : ℤ)*y + (y : ℤ)*z + z*w = 0
  · obtain ⟨x, y, z, w, hx, norm, cross⟩ := zero
    refine ⟨?_, fun one => ?_⟩
    · exact (Set.ncard_pos (finite n)).2 ⟨(x,y,z,w), zeroP hx cross norm⟩
    · apply binary n hn _ one
      refine ⟨x, y, hx, ?_⟩
      exact (zero_forces_two_or_binary hx cross norm).resolve_left (by omega)
  · apply absent n hn
    intro x y z w hx norm cross
    exact zero ⟨x,y,z,w,hx,norm,cross⟩

end OMA.R_oeis_a273826_R1_H2_R1
